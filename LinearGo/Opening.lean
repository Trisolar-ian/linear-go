import LinearGo.Game
namespace LinearGo
open Cell

theorem shortKo {a h} (fair : Fair a) (cl : Clean [E,W,B,E,B])
    (lv : Live [E,W,B,E,B]) (w : Wins a h [B,E,B,E,B] [E,W,B,E,B]) : False := by
  cases w with
  | pass _ _ f =>
    have m : Move W [E,W,B,E,B] [E,W,E,W,E] := ⟨[B,W,E],[B],rfl,rfl,rfl⟩
    exact guard fair cl lv (f _ m) m (Safe.free 0 [W,E] (by decide))
  | stone b ne _ _ _ _ =>
    have e : outcomes B [E,W,B,E,B] = [[B,E,B,E,B]] := by decide
    exact ne (List.mem_singleton.mp (e ▸ b.mem : _ ∈ [[B,E,B,E,B]]))

theorem safeFive {a h} (fair : Fair a) (cl : Clean [B,E,B,W,E])
    (lv : Live [B,E,B,W,E]) (w : Wins a h [B,E,B,E,E] [B,E,B,W,E]) : False := by

  cases w with
  | pass _ _ f =>
    have m : Move W [B,E,B,W,E] [E,W,E,W,E] := ⟨[B],[B,W,E],rfl,rfl,rfl⟩
    exact guard fair cl lv (f _ m) m (Safe.free 0 [W,E] (by decide))
  | stone b _ _ _ _ f =>
    have e : outcomes B [B,E,B,W,E] = [[B,E,B,E,B]] := by decide
    have g := b.mem
    rw [e,List.mem_singleton] at g; subst_vars
    have m : Move W [B,E,B,E,B] [E,W,B,E,B] := ⟨[B],[B,E,B],rfl,rfl,rfl⟩
    exact shortKo fair (m.clean (by decide) (b.clean (by decide) cl))
      (m.live (by decide) (b.live (by decide) lv)) (f _ m (by decide))

theorem center {a h} (fair : Fair a) (cl : Clean [E,W,B,E,E])
    (lv : Live [E,W,B,E,E]) (w : Wins a h [E,E,B,E,E] [E,W,B,E,E]) : False := by
  cases w with
  | pass _ _ f =>
    have m : Move W [E,W,B,E,E] [E,W,E,W,E] := ⟨[B,W,E],[E],rfl,rfl,rfl⟩
    exact guard fair cl lv (f _ m) m (Safe.free 0 [W,E] (by decide))
  | stone b _ _ _ _ f =>
    have e : outcomes B [E,W,B,E,E] = [[B,E,B,E,E],[E,W,B,B,E],[E,W,B,E,B]] := by decide
    have g := b.mem
    have l := b.live (by decide) lv
    have c := b.clean (by decide) cl
    simp only [e,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl
    · have m : Move W [B,E,B,E,E] [B,E,B,W,E] := ⟨[B,E,B],[E],rfl,rfl,rfl⟩
      exact safeFive fair (m.clean (by decide) c) (m.live (by decide) l) (f _ m (by decide))
    · have m : Move W [E,W,B,B,E] [E,W,E,E,W] := ⟨[B,B,W,E],[],rfl,rfl,rfl⟩
      exact guard fair c l (f _ m (by decide)) m (Safe.free 0 [E,W] (by decide))
    · have m : Move W [E,W,B,E,B] [E,W,E,W,E] := ⟨[B,W,E],[B],rfl,rfl,rfl⟩
      exact guard fair c l (f _ m (by decide)) m (Safe.free 0 [W,E] (by decide))

theorem emptyStone {s n} (mb : Move B (blank n) s) :
    ∃ i j, n = i+1+j ∧ s = blank i ++ B::blank j := by
  obtain ⟨l,r,he,_,rfl⟩ := mb
  have aux : ∀ t : Board, (∀ x ∈ t, x = E) → t = blank t.length := by
    intro t h
    induction t with
    | nil => rfl
    | cons x t ih =>
      simp at h
      rw [h.1, List.length_cons]
      exact congrArg (E :: ·) (ih h.2)
  have f : ∀ x ∈ l.reverse ++ E::r, x = E := by rw [← he]; simp [blank]
  simp only [List.forall_mem_append,List.forall_mem_cons,List.mem_reverse] at f
  have q := aux l (by simpa using f.1)
  have g := aux r f.2.2
  have len := congrArg List.length he
  refine ⟨l.length,r.length,by simp [blank] at len;omega,?_⟩
  have h : ∀ t : Board, t = blank t.length → (ray B t).1 = blank t.length := by
    intro t ht;rw [ht];simp [blank]; cases t.length <;> rfl
  simp [put,h _ q,h _ g,blank]

def Attack (a : Board → Prop) (n : Nat) (h : List Board) (z : Board) :=
    ∀ t, Move W z t → t ≠ blank n → Wins a (t::z::h) z t

theorem leftOpen {n h a u} (ha : Fair a) (cl : Clean (E::E::E::u))
    (lv : Live (E::E::E::u)) (f : Attack a n h (E::E::E::u))
    (hu : W ∉ u) : False := by
  have m : Move W (E::E::E::u) (E::W::E::u) := ⟨[E],E::u,rfl,rfl,rfl⟩
  have ne : E::W::E::u ≠ blank n := by
    intro e; have hh : W ∈ blank n := e ▸ (by simp : W ∈ E::W::E::u)
    simp [blank] at hh
  have hr : risk u = false := by
    cases u with
    | nil => rfl
    | cons x xs => cases x <;> first | rfl | simp at hu
  exact guard ha cl lv (f _ m ne) m (.free 0 u (by simp [hr]))

theorem Attack.flip {a n h z} (f : Attack a n h z) :
    Attack (fun t => a t.reverse) n (h.map List.reverse) z.reverse := by
  intro t m ne
  have q := m.mirror
  rw [List.reverse_reverse] at q
  have e : t.reverse ≠ blank n := by
    intro he; apply ne; simpa [blank] using congrArg List.reverse he
  simpa using (f _ q e).flip

/-- White can prevent a strict Black win, for every n ≥ 5. -/
theorem whiteHolds {a n h} (ha : Fair a) (hn : 5 ≤ n) :
    ¬ Wins a h (blank n) (blank n) := by
  intro w
  cases w with
  | pass he _ _ => exact ha _ (by simp [blank]) he
  | stone b _ _ _ _ f =>
    have g : Attack a n h _ := f
    have c := b.clean (by decide) (blank_clean n)
    have l := b.live (by decide) (blank_live n)
    obtain ⟨i,j,rfl,rfl⟩ := emptyStone b
    by_cases hi : 3 ≤ i
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_comm 3 i] at c l g
      exact leftOpen (u:=blank i ++ B::blank j) ha c l g (by simp [blank])
    by_cases hj : 3 ≤ j
    · have cf := cleanFlip c
      have lf := liveFlip l
      have gf := g.flip
      have e : (blank i ++ B::blank j).reverse = blank j ++ B::blank i := by simp [blank]
      rw [e] at cf lf gf
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [Nat.add_comm 3 j] at cf lf gf
      exact leftOpen (u:=blank j ++ B::blank i) (fun s hs => ha _ (by simpa using hs))
        cf lf gf (by simp [blank])
    have ii : i=2 := by omega
    have jj : j=2 := by omega
    subst i j
    have m : Move W [E,E,B,E,E] [E,W,B,E,E] := ⟨[E],[B,E,E],rfl,rfl,rfl⟩
    exact center ha (m.clean (by decide) c) (m.live (by decide) l) (g _ m (by decide))

theorem simpleKo (n : Nat) (hn : 5 ≤ n) :
    ¬ Wins (fun s => area s > 0) [blank n] (blank n) (blank n) :=
  whiteHolds standard hn
end LinearGo
