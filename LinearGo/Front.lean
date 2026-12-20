import LinearGo.Board
namespace LinearGo
open Cell
def P (m : Nat) : Board := E :: W :: List.replicate m W
def front (m : Nat) (r : Board) := P m ++ r
def block (m k : Nat) (r : Board) := front m (B::run B k (E::r))
@[simp] theorem papp (m : Nat) (t : Board) : P m ++ t = E::W::run W m t := rfl
theorem front_step (m : Nat) (t : Board) : front (m+1) t = front m (W::t) := by
  simp [front,run,List.replicate_succ']
theorem front_inj {m : Nat} {a b : Board} : front m a = front m b ↔ a=b := by
  simp only [front,List.append_cancel_left_eq]
theorem revP (m : Nat) : (P m).reverse = W :: run W m [E] := by
  simp [P,run]
  rw [show [W,E] = [W] ++ [E] from rfl, ← List.append_assoc]
  rw [← List.replicate_succ', List.replicate_succ]; rfl
theorem pRay (m : Nat) (c : Cell) :
    ray c (P m).reverse = ((P m).reverse,decide (W=c)) := by
  rw [revP]
  exact ray_gap (by decide : W ≠ E) m []

theorem rlive (s : Board) (h : (ray B s).2 = true) :
    ∃ k r, (ray B s).1 = run B k (E::r) := by
  cases s with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨n,t,rfl,ht⟩ := decomp x xs
    cases x with
    | E => exact ⟨0,_,rfl⟩
    | W =>
      simp [ray, span_run n ht] at h ⊢
      split at h
      · contradiction
      · rename_i hf; exact ⟨0,run E n t,by simp [hf]⟩
    | B =>
      simp [ray,span_run n ht,gap] at h
      cases t with
      | nil => contradiction
      | cons y ys =>
        simp at h
        subst y
        exact ⟨n+1,ys,by simp [ray,span_run n ht]⟩

theorem placed {m r z} (mov : Move B (front m (E::r)) z) :
    (∃ s, z = front m (E::s)) ∨
    (∃ k t, z = block m k t ∧ (ray B r).1 = run B k (E::t)) := by
  rcases mov.cut with ⟨rfl,h⟩ | h | ⟨u,v,h,rfl,hb⟩
  · simp [pRay] at h
    obtain ⟨k,t,ht⟩ := rlive r h
    exact .inr ⟨k,t,by simp only [put,pRay,List.reverse_reverse,ht];rfl,ht⟩
  · exact .inl h
  · obtain ⟨rfl,rfl⟩ := splitSingle (s:=[]) (t:=W::List.replicate m W)
        (by simp) (by simp) h
    have q := ray_gap (c:=B) (by decide : W ≠ E) m r
    change (false || (ray B (run W (m+1) (E::r))).2) = true at hb
    rw [q] at hb; contradiction

def Q (m k : Nat) := P m ++ B::List.replicate k B
theorem revQ (m k : Nat) : (Q m k).reverse = B::run B k (P m).reverse := by
  unfold Q
  rw [List.reverse_append, show B::List.replicate k B = List.replicate (k+1) B from
    List.replicate_succ.symm,List.reverse_replicate,List.replicate_succ]
  rfl
theorem qRay (m k : Nat) :
    ray B (Q m k).reverse = ((Q m k).reverse,false) ∧
    ray W (Q m k).reverse = (run E (k+1) (P m).reverse,true) := by
  have h : (P m).reverse.head? ≠ some B := by simp [revP]
  rw [revQ]
  simp [ray,span_run k h]
  simp [gap,revP]

theorem extendB {m k r z} (mov : Move B (block m k r) z) :
    z = B :: run E (m+1) (B::run B k (E::r)) ∨ ∃ j t, z = block m j t := by
  have e : block m k r = Q m k ++ E::r := by simp [block,Q,front,run]
  rw [e] at mov
  rcases mov.cut with ⟨rfl,h⟩ | ⟨t,rfl⟩ | ⟨u,v,h,rfl,_⟩
  · simp [(qRay m k).1] at h
    obtain ⟨j,t,ht⟩ := rlive r h
    right; refine ⟨k+1+j,t,?_⟩
    simp only [put,(qRay m k).1,List.reverse_reverse,ht]
    simp [block,Q,front,run, show k+1+j=k+(j+1) by omega]
    clear mov e
    induction k with
    | zero => simp [List.replicate_succ]
    | succ k ih => rw [Nat.succ_add];simp only [List.replicate_succ,List.cons_append]; exact congrArg (B :: ·) ih
  · exact .inr ⟨k,t,by simp [block,Q,front,run]⟩
  · let b := B :: List.replicate k B
    have h' : [] ++ E :: (W :: (List.replicate m W ++ b)) = u ++ E::v := by
      simpa [Q,P,b] using h
    obtain ⟨rfl,rfl⟩ := splitSingle (by simp) (by simp [b]) h'
    have q := span_run m (by simp : (B::run B k (E::r)).head? ≠ some W)
    left
    simp only [List.cons_append,List.append_assoc]
    change put B [] (W::run W m (B::run B k (E::r))) = _
    simp [put,ray,q,gap]

/-- Isolated white stone in atari, with only the gap to its left. -/
def risk : Board → Bool
  | [W] | W::B::_ => true
  | _ => false

/-- Two liberties, possibly with a ko, or one liberty and at least two stones. -/
inductive Safe (p : Board) : Board → Prop
  | free (m r) (ko : risk r = true → p = front m (B::E::r.tail)) :
      Safe p (front m (E::r))
  | tight (m k r) : Safe p (block (m+1) k r)
  | final (m) : Safe p (front (m+1) [])

theorem unaltered {s} (h : risk (W :: (ray W s).1) = true) : (ray W s).1 = s := by
  cases s with
  | nil => rfl
  | cons x xs =>
    obtain ⟨n,t,rfl,ht⟩ := decomp x xs
    cases x <;> simp [ray,span_run n ht] at h ⊢
    split
    · rfl
    · rename_i hh; simp [hh,risk] at h

theorem capture (m k r) :
    let z := front m (run E (k+1) (W::(ray W r).1))
    Move W (block m k r) z ∧ Safe (block m k r) z := by
  dsimp only
  constructor
  · refine ⟨(Q m k).reverse,r,by simp [block,Q,front,run],by simp [(qRay m k).2],?_⟩
    simp only [put,(qRay m k).2,run,List.reverse_append,List.reverse_replicate,
      List.reverse_reverse,List.append_assoc,front]
  · apply Safe.free
    change risk (run E k (W::(ray W r).1)) = true → block m k r = front m (B::E::(run E k (W::(ray W r).1)).tail)
    cases k with
    | zero =>
      simp only [run_z]
      intro h
      simp [block,unaltered h]
    | succ k => simp [risk]

theorem takeback (m : Nat) (r : Board) (hr : risk r = false) :
    Move W (B :: run E (m+2) r) (front 0 (E :: run E m r)) ∧
    Safe (B :: run E (m+2) r) (front 0 (E :: run E m r)) := by
  constructor
  · exact ⟨[B],E :: run E m r,rfl,rfl,rfl⟩
  · apply Safe.free
    change risk (run E m r) = true → _
    cases m with
    | zero => simp [hr]
    | succ => simp [risk]
