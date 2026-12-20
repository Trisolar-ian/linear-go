import LinearGo.Clean
namespace LinearGo
open Cell
def lib : Board → Bool
  | [] => false
  | E::_ => true
  | W::_ => false
  | B::xs => lib xs
theorem lib_b (n : Nat) (t) : lib (run B n t) = lib t := by
  induction n <;> simp_all [lib]
theorem lib_append {s} (h : lib s = true) (t) : lib (s++t) = true := by
  induction s with
  | nil => contradiction
  | cons x xs ih => cases x <;> simp_all [lib]
def Live (s : Board) := ∀ l r : Board, s = l.reverse ++ B::r → lib l = true ∨ lib r = true
theorem liveFlip {s} (h : Live s) : Live s.reverse := by
  intro l r he
  exact (h r l (by simpa using congrArg List.reverse he)).symm

def Side (x s : Board) := ∀ l r : Board, s = l ++ B::r → lib (l.reverse ++ x) = true ∨ lib r = true

theorem side_head {x s} (h : Side x (B::s)) : lib x = true ∨ lib s = true :=
  h [] s rfl
theorem sideTail {x y s} (h : Side x (y::s)) : Side (y::x) s := by
  intro l r he
  simpa using h (y::l) r (by simp [he])
theorem sideCons {x y s} (h : Side (y::x) s)
    (a : y = B → lib x = true ∨ lib s = true) : Side x (y::s) := by
  rintro (_|⟨z,l⟩) b he
  · simp at he
    simpa [he.2] using a he.1
  · simp at he
    simpa [he.1] using h l b he.2

theorem sideMono {x y s} (h : Side x s) (e : lib x = true → lib y = true) :
    Side y s := by
  have step : ∀ a : Board, lib (a++x) = true → lib (a++y) = true := by
    intro a; induction a with
    | nil => exact e
    | cons c a ih => cases c <;> simp_all [lib]
  intro a b eq
  exact (h a b eq).imp (step _) id

theorem getSide {l r : Board} (h : Live (l.reverse ++ E::r)) : Side (E::l) r := by
  rintro a b rfl
  exact h (a.reverse ++ E::l) b (by simp)

theorem sideReplace {x y s} {n : Nat}
    (h : Side x (run B (n+1) s)) (_hs : s.head? ≠ some B) :
    Side y (run E (n+1) s) := by
  induction n generalizing x y with
  | zero =>
    apply sideCons _ (by simp)
    apply sideMono (sideTail h)
    simp [lib]
  | succ n ih => exact sideCons (ih (sideTail h)) (by simp)

theorem sideRay {l s} (h : Side (E::l) s) (c : Cell) (z : Board) (hc : c ≠ E)
    (ok : ((ray c s).2 || (ray c z).2) = true) :
    Side (c::(ray c z).1) (ray c s).1 := by
  cases s with
  | nil => exact fun a b he => by simp [ray] at he
  | cons x xs =>
    obtain ⟨n,t,rfl,ht⟩ := decomp x xs
    cases x with
    | E => exact sideCons (sideMono (sideTail h) (by simp [lib])) (by simp)
    | W =>
      generalize (ray c z).1 = zz
      simp only [ray,span_run n ht]
      split
      · exact sideCons (sideMono (sideTail h) (by simp [lib])) (by simp)
      split
      · exact sideCons (sideMono (sideTail h) (by simp [lib])) (by simp)
      · have aux : ∀ (j : Nat) (p q : Board), Side p (run W j t) →
            (lib p = true → lib q = true) → Side q (run E j t) := by
          intro j; induction j with
          | zero => exact fun p q h e => sideMono h e
          | succ j ih =>
            intro p q h _
            exact sideCons (ih _ _ (sideTail h) (by simp [lib])) (by simp)
        exact sideCons (aux n _ _ (sideTail h) (by simp [lib])) (by simp)
    | B =>
      cases c with
      | B =>
        rcases Bool.or_eq_true_iff.mp ok with hh|hh
        · simp [ray,span_run n ht,gap] at hh
          cases t with
          | nil => contradiction
          | cons y ys =>
            simp at hh; subst y
            have aux : ∀ (k : Nat) (p q : Board), Side p (run B k (E::ys)) →
                  Side q (run B k (E::ys)) := by
              intro k
              induction k with
              | zero => exact fun p q h => sideCons (sideMono (sideTail h) (by simp [lib])) (by simp)
              | succ k ih =>
                intro p q h
                exact sideCons (ih _ _ (sideTail h)) (by intro _;exact Or.inr (lib_b k (E::ys)))
            exact aux (n+1) _ _ h
        · apply sideMono h
          obtain ⟨k,u,e⟩ := rlive z hh
          simp [lib,e,lib_b]
      | E => contradiction
      | W =>
        generalize (ray W z).1 = zz
        simp only [ray,span_run n ht,reduceCtorEq,ite_false]
        split
        · rename_i q
          simp [gap] at q
          cases t with
          | nil => contradiction
          | cons y ys =>
            simp at q; subst y
            have aux : ∀ (k : Nat) (p q : Board), Side p (run B k (E::ys)) →
                  Side q (run B k (E::ys)) := by
              intro k
              induction k with
              | zero => exact fun p q h => sideCons (sideMono (sideTail h) (by simp [lib])) (by simp)
              | succ k ih =>
                intro p q h
                exact sideCons (ih _ _ (sideTail h)) (by intro _;exact Or.inr (lib_b k (E::ys)))
            exact aux (n+1) _ _ h
        · exact sideReplace (n:=n) h ht

theorem Move.live {s t c} (m : Move c s t) (hc : c ≠ E) (h : Live s) : Live t := by
  obtain ⟨l,r,rfl,hl,rfl⟩ := m
  have g := sideRay (getSide h) c l hc (by rwa [Bool.or_comm])
  have f := sideRay (getSide (l:=r) (r:=l) (by simpa using liveFlip h)) c r hc hl
  intro a b he
  unfold put at he
  rcases List.append_eq_append_iff.mp he with ⟨d,hd,hq⟩|⟨d,hd,hq⟩
  · cases d with
    | nil =>
      simp at hd hq
      rw [hd, ← hq.2]
      have cc := hq.1; subst c
      rcases Bool.or_eq_true_iff.mp hl with h'|h'
      · obtain ⟨k,u,e⟩ := rlive _ h'
        exact .inl (by rw [e,lib_b];rfl)
      · obtain ⟨k,u,e⟩ := rlive _ h'
        exact .inr (by rw [e,lib_b];rfl)
    | cons x xs =>
      simp at hq
      have j := congrArg List.reverse hd
      simp [hq.1] at j
      rw [j]
      rw [← hq.1]; exact g xs b hq.2
  · cases d with
    | nil =>
      simp at hd hq
      rw [← hd,hq.2]
      have cc := hq.1; subst c
      rcases Bool.or_eq_true_iff.mp hl with h'|h'
      · obtain ⟨k,u,e⟩ := rlive _ h'
        exact .inl (by rw [e,lib_b];rfl)
      · obtain ⟨k,u,e⟩ := rlive _ h'
        exact .inr (by rw [e,lib_b];rfl)
    | cons x xs =>
      simp at hq
      have j := congrArg List.reverse hd
      simp [← hq.1] at j
      simpa [hq.2] using (f xs.reverse a j).symm

theorem liveRun {a t} {k : Nat} (h : Live (a ++ W::B::run B k t))
    (ht : t.head? ≠ some B) : gap t = true := by
  have e := h (W::a.reverse) (run B k t) (by simp)
  simp [lib,lib_b] at e
  cases t with
  | nil => contradiction
  | cons x xs => cases x <;> simp_all [lib,gap]

end LinearGo
