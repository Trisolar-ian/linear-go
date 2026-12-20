import LinearGo.Live
namespace LinearGo
open Cell

def Answer (s z : Board) : Prop :=
  ∃ y, Move W z y ∧ y ≠ s ∧ Safe z y

theorem restore {m r k t p}
    (ko : risk r = true → p = front m (B::E::r.tail))
    (new : block m k t ≠ p) (b : (ray B r).1 = run B k (E::t)) :
    Answer (front m (E::r)) (block m k t) := by
  have h := capture m k t
  refine ⟨_,h.1,?_,h.2⟩
  intro e; rw [run_s,front_inj] at e
  have er := (List.cons.inj e).2; subst r
  cases k with
  | succ k => simp [ray] at b
  | zero =>
    simp only [run_z] at *
    obtain ⟨j,v,hv,hv'⟩ := decomp W (ray W t).1
    rw [hv] at b
    simp [ray,span_run j hv'] at b
    split at b
    · simp at b
    · rename_i hb
      simp at b
      cases v with
      | nil =>
        subst t
        cases j with
        | zero =>
          have e := ko (by rw [hv];rfl)
          exact new (by rw [e,hv];rfl)
        | succ j => simp [ray] at hv
      | cons x xs =>
        cases x with
        | W => simp at hv'
        | E => contradiction
        | B =>
          subst t
          cases j with
          | zero =>
            have e := ko (by rw [hv];rfl)
            exact new (by rw [e,hv];rfl)
          | succ j => simp [ray] at hv

theorem join (m : Nat) (r : Board) :
    Move W (front m (E::r)) (front (m+1) (ray W r).1) := by
  refine ⟨(P m).reverse,r,by simp [front],by simp [pRay],?_⟩
  rw [front_step];simp [put,pRay,front]

theorem tightEnd {m z} (h : Move B (front (m+1) []) z) :
    Answer (front (m+1) []) z := by
  obtain ⟨l,r,f,_,rfl⟩ := h
  have f' : [] ++ E::List.replicate (m+2) W = l.reverse ++ E::r := by simpa [front,P,List.replicate_succ] using f
  obtain ⟨hl,rfl⟩ := splitSingle (by simp) (by simp) f'
  simp at hl; subst l
  have e : put B [] (List.replicate (m+2) W) = B::run E (m+2) [] := by
    have u := span_run (m+1) (by simp : ([] : Board).head? ≠ some W)
    rw [List.replicate_succ, show List.replicate (m+1) W = run W (m+1) [] by simp [run]]
    change put B [] (W::run W (m+1) []) = _
    simp only [put,ray,u];rfl
  rw [e]
  have q := takeback m [] rfl
  exact ⟨_,q.1,by simp [front,P,List.replicate_succ],q.2⟩

theorem safeJoined {p : Board} {m : Nat} {t : Board}
    (live : Live (front (m+1) t)) (hn : t.head? ≠ some W)
    (no : ∀ r, t = E::r → risk r = false) : Safe p (front (m+1) t) := by
  cases t with
  | nil => exact .final _
  | cons x xs =>
    cases x with
    | W => contradiction
    | E => exact .free _ _ (by simp [no xs rfl])
    | B =>
      obtain ⟨n,t,rfl,ht⟩ := decomp B xs
      rw [front_step] at live
      have h := liveRun live ht
      cases t with
      | nil => contradiction
      | cons y ys =>
        simp [gap] at h
        subst y
        exact .tight m n ys

theorem riskJoin {m r} (h : risk r = true)
    (live : Live (front m (E::r))) :
    Safe (front m (E::r)) (front (m+1) (ray W r).1) := by
  have f := (join m r).live (by decide) live
  match r with
  | [W] =>
    change Safe _ (front (m+1) [W])
    rw [← front_step]; exact .final _
  | W::B::t =>
    change Live (front (m+1) (W::B::t)) at f
    rw [← front_step] at f
    have q := safeJoined (p:=front m (E::W::B::t)) f (by simp) (by simp)
    rw [front_step (m+1)] at q
    exact q
  | [] | E::_ | B::_ | W::E::_ | W::W::_ => contradiction

theorem front_run (m j : Nat) (r : Board) :
    front m (run W j r) = front (m+j) r := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih => rw [run_s,← front_step,ih,Nat.add_right_comm];rfl

theorem afterPass {m r} (cl : Clean (front m (E::r))) (lv : Live (front m (E::r))) :
    ∃ y, Move W (front m (E::r)) y ∧ Safe (front m (E::r)) y ∧
      (y.count B = (front m (E::r)).count B ∨ ∃ u, y = front m (W::u)) := by
  obtain ⟨j,v,hj,hv⟩ := decomp W (ray W r).1
  by_cases bad : ∃ t, v = E::t ∧ risk t = true
  · obtain ⟨t,rfl,ht⟩ := bad
    have eq : r = run W j (E::t) := by
      cases r with
      | nil => exact hj
      | cons x xs =>
        cases x with
        | E | W => exact hj
        | B =>
          obtain ⟨n,s,rfl,hs⟩ := decomp B xs
          simp [ray,span_run n hs] at hj
          split at hj
          · exact hj
          · cases j with
            | succ => simp at hj
            | zero =>
              simp at hj
              subst t
              cases n with
              | succ n => contradiction
              | zero =>
                cases s with
                | nil => contradiction
                | cons y ys =>
                  cases y with
                  | E | B => contradiction
                  | W =>
                    have q : edge ys = B := by
                      cases ys with
                      | nil => rfl
                      | cons z zs => cases z <;> first | rfl | contradiction
                    exact False.elim (cl (B::E::(P m).reverse) ys (by simp [front,run]) rfl q)
    subst r
    have eqt : (ray W t).1 = t := by
      cases t with
      | nil => contradiction
      | cons x xs => cases x <;> first | rfl | contradiction
    let a := P m ++ E :: List.replicate j W
    have f : ray W a.reverse = (a.reverse,true) := by
      have g : a.reverse = run W j (E::(P m).reverse) := by simp [a,run,P]
      rw [g]; cases j with
      | zero => rfl
      | succ j => exact ray_gap (by decide : W ≠ E) j _
    refine ⟨a ++ W::t, ⟨a.reverse,t,by simp [a,front,run],by simp [f],by simp [put,f,eqt]⟩,?_,.inl (by simp [a,front,run])⟩
    change Safe _ ((P m ++ E::List.replicate j W) ++ W::t)
    rw [List.append_assoc,List.cons_append,show List.replicate j W ++ W::t = run W (j+1) t by simp [run,List.replicate_succ']]
    apply Safe.free
    cases j with
    | succ j => simp [risk]
    | zero =>
      cases t with
      | nil => contradiction
      | cons x xs => cases x <;> first | contradiction | simp [risk]
  · refine ⟨_,join m r,?_,.inr ⟨_,front_step _ _⟩⟩
    have f := (join m r).live (by decide) lv
    rw [hj,front_run, Nat.add_right_comm] at f ⊢
    apply safeJoined f hv
    intro u hu
    exact Bool.eq_false_iff.mpr (fun hh => bad ⟨u,hu,hh⟩)

theorem reply {p s z} (ok : Safe p s) (lv : Live s) (cl : Clean s)
    (mb : Move B s z) (ne : z ≠ p) : Answer s z := by
  cases ok with
  | free m r ko =>
    rcases placed mb with ⟨t,rfl⟩ | ⟨k,t,rfl,h⟩
    · obtain ⟨y,w,g,f⟩ := afterPass (mb.clean (by decide) cl) (mb.live (by decide) lv)
      refine ⟨y,w,?_,g⟩
      rcases f with eq | ⟨u,rfl⟩
      · have hh := mb.more; intro he;rw [he] at eq;omega
      · rw [Ne,front_inj]; simp
    · exact restore ko ne h
  | tight m k r =>
    rcases extendB mb with rfl | ⟨j,t,rfl⟩
    · have h := takeback m (B::run B k (E::r)) rfl
      exact ⟨_,h.1,by simp [block,front],h.2⟩
    · have h := capture (m+1) j t
      refine ⟨_,h.1,?_,h.2⟩
      unfold block
      rw [Ne, front_inj,run_s E]; simp
  | final m => exact tightEnd mb

end LinearGo
