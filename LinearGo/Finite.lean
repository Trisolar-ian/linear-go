import LinearGo.Board

namespace LinearGo
open Cell

/-- A finite superset of the boards that can arise. -/
def universeOf : Nat → List Board
  | 0 => [[]]
  | n+1 => [E,W,B].flatMap (fun c => (universeOf n).map (c :: ·))

theorem containsBoard (s : Board) : s ∈ universeOf s.length := by
  induction s with
  | nil => simp [universeOf]
  | cons x s ih =>
    rw [List.length_cons,universeOf]
    exact List.mem_flatMap.mpr ⟨x,by cases x <;> simp, List.mem_map.mpr ⟨s,ih,rfl⟩⟩

def unused (n : Nat) (h : List Board) :=
  (universeOf n).filter (fun s => !h.contains s)

/-- One unit for a possible pass and two per unseen board. -/
def clock (n : Nat) (h : List Board) (passed : Bool) :=
  2 * (unused n h).length + (if passed then 0 else 1)

theorem clockPass (n : Nat) (s : Board) (h : List Board) (seen : s ∈ h) :
    clock n (s::h) true < clock n h false := by
  have eq : unused n (s::h) = unused n h := by
    unfold unused
    apply List.filter_congr
    intro a _
    by_cases e : a = s
    · simp [e,seen]
    · simp [e]
  simp [clock,eq]

theorem clockStone {s t c} (m : Move c s t) (h : List Board) (passFlag : Bool)
    (fresh : t ∉ h) : clock s.length (t::h) false < clock s.length h passFlag := by
  have ht : t ∈ unused s.length h := by
    unfold unused; rw [← m.length]
    exact List.mem_filter.mpr ⟨containsBoard t,by simp [fresh]⟩
  have eq : unused s.length (t::h) = (unused s.length h).filter (· != t) := by
    simp only [unused,List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases e : a = t <;> simp [e]
  have less : ∀ xs : List Board, t ∈ xs → (xs.filter (· != t)).length < xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons a xs ih =>
      intro mem
      by_cases e : a = t
      · simp [e]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · have hh := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
        simpa [e] using hh
  have le := less _ ht
  unfold clock
  rw [eq]
  split <;> omega
end LinearGo
