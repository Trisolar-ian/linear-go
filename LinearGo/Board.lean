import Std
namespace LinearGo

inductive Cell where
  | E | W | B
  deriving DecidableEq, Repr
open Cell
abbrev Board := List Cell

def run (a : Cell) (n : Nat) (s : Board) := List.replicate n a ++ s
@[simp] theorem run_s (a n s) : run a (n+1) s = a :: run a n s := by
  simp [run, List.replicate_succ]
@[simp] theorem run_z (a s) : run a 0 s = s := rfl
@[simp] theorem len_run (a n s) : (run a n s).length = n + s.length := by simp [run]

/-- Split off the (possibly empty) initial string of colour c. -/
def spanC (c : Cell) : Board → Nat × Board
  | [] => (0,[])
  | x::xs => if x = c then
      let r := spanC c xs
      (r.1+1,r.2)
    else (0,x::xs)

theorem decomp (a : Cell) (s : Board) :
    ∃ n t, s = run a n t ∧ t.head? ≠ some a := by
  induction s with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons x xs ih =>
    by_cases h : x = a
    · obtain ⟨n,t,rfl,ht⟩ := ih
      exact ⟨n+1,t,by simp [h],ht⟩
    · exact ⟨0,x::xs,rfl,by simpa using h⟩

theorem span_run {a : Cell} {t : Board} (n : Nat) (h : t.head? ≠ some a) :
    spanC a (run a n t) = (n,t) := by
  induction n with
  | zero => cases t <;> simp_all [spanC]
  | succ n ih => simp [spanC,ih]

def gap (s : Board) : Bool := s.head? == some E

/-- Inspect a ray pointing outwards from a vacancy. Return the new ray
and whether it gives the newly played stone a liberty after captures. -/
def ray (c : Cell) (s : Board) : Board × Bool :=
  match s with
  | [] => ([],false)
  | E::t => (E::t,true)
  | a::t =>
    let z := spanC a t
    if a = c then (s,gap z.2)
    else if gap z.2 then (s,false)
    else (run E (z.1+1) z.2,true)

def put (c : Cell) (l r : Board) : Board :=
  (ray c l).1.reverse ++ c :: (ray c r).1

/-- l points left, beginning at the neighbour of the played stone. -/
def Move (c : Cell) (s t : Board) : Prop :=
  ∃ l r, s = l.reverse ++ E::r ∧
    ((ray c l).2 || (ray c r).2) = true ∧ t = put c l r

theorem ray_len (c : Cell) (s : Board) : (ray c s).1.length = s.length := by
  cases s with
  | nil => rfl
  | cons x xs =>
    obtain ⟨n,u,rfl,h⟩ := decomp x xs
    cases x <;> simp [ray,span_run n h] <;> repeat' (first | split | simp)

theorem Move.length {c s t} (m : Move c s t) : t.length = s.length := by
  obtain ⟨l,r,rfl,_,rfl⟩ := m
  simp [put,ray_len]

theorem Move.mirror {c s t} (m : Move c s t) : Move c s.reverse t.reverse := by
  obtain ⟨l,r,rfl,h,rfl⟩ := m
  exact ⟨r,l,by simp, by simpa [Bool.or_comm] using h, by simp [put]⟩

theorem splitE {a b : Board} {s : Board} (e : s = a ++ E::b) {u v : Board}
    (f : s = u ++ E::v) :
    (a=u ∧ b=v) ∨ (∃ t, u=a++E::t ∧ b=t++E::v) ∨
      (∃ t, a=u++E::t ∧ v=t++E::b) := by
  subst s
  induction a generalizing u with
  | nil =>
    cases u with
    | nil => simp_all
    | cons x xs => simp at f; exact .inr (.inl ⟨xs,by simp [f.1],f.2⟩)
  | cons x xs ih =>
    cases u with
    | nil => simp at f; exact .inr (.inr ⟨xs,by simp [f.1],f.2.symm⟩)
    | cons y ys =>
      simp at f
      rcases ih f.2 with ⟨rfl,rfl⟩ | ⟨t,rfl,he⟩ | ⟨t,rfl,he⟩
      · simp [f.1]
      · exact .inr (.inl ⟨t,by simp [f.1],he⟩)
      · exact .inr (.inr ⟨t,by simp [f.1],he⟩)

theorem ray_far (c : Cell) (a b : Board) :
    ∃ t, (ray c (a ++ E::b)).1 = t ++ E::b := by
  cases a with
  | nil => exact ⟨[],rfl⟩
  | cons x xs =>
    obtain ⟨n,u,rfl,h⟩ := decomp x xs
    have helper : ∀ d : Cell, d ≠ E → u.head? ≠ some d →
        ∃ t, (ray c (d :: (run d n u ++ E::b))).1 = t ++ E::b := by
      intro d h1 h2
      have q : (u ++ E::b).head? ≠ some d := by cases u <;> simp_all [Ne.symm h1]
      have f : run d n u ++ E::b = run d n (u ++ E::b) := by simp [run]
      rw [f]
      cases d <;> try contradiction
      all_goals simp [ray,span_run n q]
      all_goals repeat' split
      all_goals simp only [run,← List.append_assoc]; exact ⟨_ :: _,rfl⟩
    cases x with
    | E => exact ⟨E :: run E n u,rfl⟩
    | W => exact helper W (by decide) h
    | B => exact helper B (by decide) h

theorem Move.cut {c : Cell} {a b z : Board} (m : Move c (a ++ E :: b) z) :
    (z = put c a.reverse b ∧ ((ray c a.reverse).2 || (ray c b).2) = true) ∨
    (∃ t, z = a ++ E::t) ∨
    (∃ u v, a = u ++ E :: v ∧ z = put c u.reverse (v ++ E :: b) ∧
       ((ray c u.reverse).2 || (ray c (v ++ E :: b)).2) = true) := by
  obtain ⟨l,r,e,h,rfl⟩ := m
  rcases splitE rfl e with ⟨hl,hr⟩ | ⟨t,hl,hr⟩ | ⟨t,hl,hr⟩
  · simp [hl,hr,h]
  · have f := congrArg List.reverse hl
    simp at f
    rw [f]
    obtain ⟨s,hs⟩ := ray_far c t.reverse a.reverse
    exact .inr (.inl ⟨s.reverse ++ c :: (ray c r).1, by simp [put,hs]⟩)
  · exact .inr (.inr ⟨l.reverse,t,hl,by simp [hr],by simpa [hr] using h⟩)

theorem splitSingle {s t l r : Board} (hs : E ∉ s) (ht : E ∉ t)
    (h : s ++ E::t = l ++ E::r) : l=s ∧ r=t := by
  rcases splitE rfl h with ⟨hl,hr⟩ | ⟨v,_,hv⟩ | ⟨v,hv,_⟩
  · exact ⟨hl.symm,hr.symm⟩
  · simp [hv] at ht
  · simp [hv] at hs

theorem ray_gap {x c : Cell} (hx : x ≠ E) (n : Nat) (t : Board) :
    ray c (run x (n+1) (E::t)) = (run x (n+1) (E::t),decide (x=c)) := by
  have h : (E::t).head? ≠ some x := by simpa using Ne.symm hx
  cases x <;> cases c <;> simp_all [ray,span_run n h,gap]
end LinearGo
namespace LinearGo
open Cell
theorem ray_count (r : Board) : (ray B r).1.count B = r.count B := by
  cases r with
  | nil => rfl
  | cons x xs =>
    obtain ⟨n,t,rfl,ht⟩ := decomp x xs
    cases x with
    | B | E => rfl
    | W =>
      simp only [ray,span_run n ht,reduceCtorEq,ite_false]
      split <;> simp [run,List.count_replicate]

theorem Move.more {s z} (m : Move B s z) : z.count B = s.count B + 1 := by
  obtain ⟨l,r,rfl,_,rfl⟩ := m
  simp [put,ray_count];omega
end LinearGo
