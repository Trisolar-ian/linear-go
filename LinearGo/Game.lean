import LinearGo.Defense
namespace LinearGo
open Cell

/-- Score margin, with mixed or empty-board regions worth zero. -/
def sideValue : Cell → Int
  | B => 1 | W => -1 | E => 0

def areaAux (last : Cell) (pending : Nat) : Board → Int
  | [] => pending * sideValue last
  | E::t => areaAux last (pending+1) t
  | a::t =>
    (if last = E ∨ last = a then pending * sideValue a else 0) +
      sideValue a + areaAux a 0 t

def area (s : Board) := areaAux E 0 s

/-- Finite Black win tree, evaluated just before a Black turn.
p is the board before the preceding White action. past includes all
visited boards. A return to p is illegal. Returning to an older
board draws, so even one such White reply refutes a Black proof.
White passes are handled at the parent node. The top-level Force predicate
records a preceding pass explicitly. -/
inductive Wins (ahead : Board → Prop) : List Board → Board → Board → Prop
  | pass {h p s} : ahead s →
      (∀ t, Move W s t → t ∉ h) →
      (∀ t, Move W s t → Wins ahead (t::s::h) s t) →
      Wins ahead h p s
  | stone {h p s z} : Move B s z → z ≠ p → z ∉ h →
      (¬ ahead z → Wins ahead (z::z::h) z z) →
      (∀ t, Move W z t → t ≠ s → t ∉ z::h) →
      (∀ t, Move W z t → t ≠ s → Wins ahead (t::z::h) z t) →
      Wins ahead h p s


def Fair (a : Board → Prop) := ∀ s : Board, B ∉ s → ¬ a s

theorem noBlack (s : Board) (h : B ∉ s) (last : Cell) (hl : last ≠ B) (k : Nat) :
    areaAux last k s ≤ 0 := by
  induction s generalizing last k with
  | nil => cases last <;> simp_all [areaAux,sideValue]
  | cons x xs ih =>
    simp at h
    cases x with
    | B => simp at h
    | E => exact ih h.2 last hl (k+1)
    | W =>
      have u := ih h.2 W (by decide) 0
      simp [areaAux,sideValue]
      split <;> omega

theorem standard : Fair (fun s => area s > 0) :=
  fun s hs => Int.not_lt.mpr (noBlack s hs E (by decide) 0)

theorem protectedEnd {a h p s} (fair : Fair a) (win : Wins a h p s) :
    Clean s → Live s → Safe p s → False := by
  induction win with
  | @pass h p s ha _ _ ih =>
    intro c l g
    have go : ∀ y, Move W s y → Safe s y → False := fun y m q =>
      ih y m (m.clean (by decide) c) (m.live (by decide) l) q
    cases g with
    | free m r ko =>
      obtain ⟨y,w,z,_⟩ := afterPass c l
      exact go y w z
    | tight m k r => exact go _ (capture _ _ _).1 (capture _ _ _).2
    | final m => exact fair _ (by simp [front,P]) ha
  | stone mb ne _ _ _ _ _ ih =>
    intro c l g
    obtain ⟨y,m,f,q⟩ := reply g l c mb ne
    exact ih y m f (m.clean (by decide) (mb.clean (by decide) c))
      (m.live (by decide) (mb.live (by decide) l)) q

theorem Wins.flip {a h p s} (win : Wins a h p s) :
    Wins (fun x => a x.reverse) (h.map List.reverse) p.reverse s.reverse := by
  have fresh : ∀ {t : Board} {hs : List Board}, t ∉ hs → t.reverse ∉ hs.map List.reverse := by
    intro t hs ht; simp [ht]
  induction win with
  | pass ha hw _ ih =>
    apply Wins.pass (by simpa using ha)
    · intro t m
      have f := m.mirror
      rw [List.reverse_reverse] at f
      simpa using fresh (hw _ f)
    · intro t m
      have f := m.mirror
      rw [List.reverse_reverse] at f
      simpa using ih _ f
  | @stone h p s z mb ne nf _ hw _ ip ih =>
    apply Wins.stone mb.mirror (by simpa using ne) (fresh nf)
    · intro q
      exact ip (by simpa using q)
    · intro t m nt
      have f := m.mirror
      rw [List.reverse_reverse] at f
      have neq : t.reverse ≠ s := fun eq => nt (by rw [← eq];simp)
      simpa using fresh (hw _ f neq)
    · intro t m nt
      have f := m.mirror
      rw [List.reverse_reverse] at f
      have neq : t.reverse ≠ s := fun eq => nt (by rw [← eq];simp)
      simpa using ih _ f neq

def outcomes (c : Cell) (s : Board) : List Board :=
  (List.range s.length).filterMap fun i =>
    let l := (s.take i).reverse
    let r := s.drop (i+1)
    if s[i]? == some E && ((ray c l).2 || (ray c r).2) then some (put c l r)
    else none

theorem Move.mem {s t c} (h : Move c s t) : t ∈ outcomes c s := by
  obtain ⟨l,r,rfl,h,rfl⟩ := h
  apply List.mem_filterMap.mpr
  refine ⟨l.reverse.length,List.mem_range.mpr (by simp),?_⟩
  have get : (l.reverse ++ E::r)[l.reverse.length]? = some E := by
    rw [List.getElem?_append_right (by omega)];simp
  have d : (l.reverse ++ E::r).drop (l.reverse.length+1) = r := by
    rw [List.drop_append];simp
  simp only [get,List.take_left,List.reverse_reverse,d,h];rfl

def blank (n : Nat) := List.replicate n E
theorem blank_clean (n) : Clean (blank n) := by
  intro l r he
  have f : W ∈ blank n := by rw [he];simp
  simp [blank] at f
theorem blank_live (n) : Live (blank n) := by
  intro l r he
  have f : B ∈ blank n := by rw [he];simp
  simp [blank] at f

theorem guard {a h p s t} (fair : Fair a) (cl : Clean s) (lv : Live s)
    (win : Wins a h p t) (m : Move W s t) (ok : Safe p t) : False :=
  protectedEnd fair win (m.clean (by decide) cl) (m.live (by decide) lv) ok

end LinearGo
