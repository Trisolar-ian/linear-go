import LinearGo.Front
namespace LinearGo
open Cell

def edge (s : Board) := s.head?.getD B
def Clean (s : Board) := ∀ l r : Board, s = l.reverse ++ W::r →
    edge l = B → edge r = B → False

def Clear (x : Cell) (s : Board) := ∀ l r : Board, s = l ++ W::r →
    (l.reverse.head?.getD x) = B → edge r = B → False

theorem cleanFlip {s} (h : Clean s) : Clean s.reverse := by
  intro l r he hl hr
  exact h r l (by simpa using congrArg List.reverse he) hr hl

theorem getClear {l r : Board} (h : Clean (l.reverse ++ E::r)) : Clear E r := by
  rintro a b rfl ha hb
  refine h (a.reverse ++ E::l) b (by simp) ?_ hb
  unfold edge
  cases k : a.reverse <;> simp [k] at ha ⊢ <;> simp_all

theorem clearTail {x y s} (h : Clear x (y::s)) : Clear y s := by
  intro a b he ha hb
  refine h (y::a) b (by simp [he]) ?_ hb
  simp only [List.reverse_cons]
  cases k : a.reverse <;> simp [k] at ha ⊢ <;> simp_all

theorem clearCons {x y s} (h : Clear y s) (a : x = B → y = W → edge s = B → False) :
    Clear x (y::s) := by
  rintro (_|⟨z,l⟩) b he ha hb
  · simp at he ha
    exact a ha he.1 (he.2.symm ▸ hb)
  · simp at he
    refine h l b he.2 ?_ hb
    simp only [List.reverse_cons] at ha
    cases k : l.reverse <;> simp [k] at ha ⊢ <;> simp_all

theorem clearE {x y s} (h : Clear x (y::s)) (h' : y ≠ W) (c) : Clear c (y::s) :=
  clearCons (clearTail h) (by simp [h'])

theorem clearRay {s} (h : Clear E s) (c : Cell) (hc : c ≠ E) :
    Clear c (ray c s).1 := by
  cases s with
  | nil => exact fun a b he => by simp [ray] at he
  | cons x xs =>
    obtain ⟨n,t,rfl,ht⟩ := decomp x xs
    have cap : Clear c (E :: run E n t) := by
      have aux : Clear E (run E n t) := by
        have f := clearTail h
        clear h
        induction n with
        | zero =>
          cases t with
          | nil => exact fun a b he => by simp at he
          | cons y ys => exact clearCons (clearTail f) (by simp)
        | succ n ih => exact clearCons (ih (clearTail f)) (by simp)
      exact clearCons aux (by simp)
    cases x with
    | E => exact clearE h (by decide) c
    | B =>
      cases c with
      | E => contradiction
      | B => exact clearE h (by decide) B
      | W =>
        simp only [ray,span_run n ht,reduceCtorEq,ite_false]
        split
        · exact clearE h (by decide) W
        · exact cap
    | W =>
      cases c with
      | E => contradiction
      | W => exact clearCons (clearTail h) (by simp)
      | B =>
        simp only [ray,span_run n ht,reduceCtorEq,ite_false]
        split
        · rename_i hgap
          apply clearCons (clearTail h)
          cases n <;> cases t <;> simp [gap,edge] at hgap ⊢ <;> simp_all
        · exact cap

theorem wEdge {s} (h : (ray W s).2 = true) : edge (ray W s).1 ≠ B := by
  cases s with
  | nil => contradiction
  | cons x xs =>
    cases x with
    | E => exact by simp [ray,edge]
    | W => exact by simp [ray,edge]
    | B =>
      simp [ray] at h ⊢
      split at h
      · contradiction
      · rename_i hh; simp [edge,hh]

theorem Move.clean {s t c} (m : Move c s t) (hc : c ≠ E) (h : Clean s) : Clean t := by
  obtain ⟨l,r,rfl,hl,rfl⟩ := m
  have g : Clear c (ray c r).1 := clearRay (getClear h) c hc
  have f : Clear c (ray c l).1 := clearRay (getClear (l:=r) (by simpa using cleanFlip h)) c hc
  intro a b he ha hb
  unfold put at he
  rcases List.append_eq_append_iff.mp he with ⟨d,hd,he'⟩|⟨d,hd,he'⟩
  · cases d with
    | nil =>
      simp at hd he'
      have cc := he'.1; subst c
      rcases Bool.or_eq_true_iff.mp hl with u|u
      · exact wEdge u (hd ▸ ha)
      · exact wEdge u (he'.2.symm ▸ hb)
    | cons x xs =>
      simp at he'
      have j := congrArg List.reverse hd
      simp [he'.1] at j
      apply g xs b he'.2 _ hb
      rw [j] at ha
      unfold edge at ha
      cases eq : xs.reverse <;> simp [eq] at ha ⊢ <;> simp_all
  · cases d with
    | nil =>
      simp at hd he'
      have cc := he'.1; subst c
      rcases Bool.or_eq_true_iff.mp hl with u|u
      · exact wEdge u (hd.symm ▸ ha)
      · exact wEdge u (he'.2 ▸ hb)
    | cons x xs =>
      simp at he'
      have j := congrArg List.reverse hd
      simp [← he'.1] at j
      apply f xs.reverse a j _ ha
      rw [List.reverse_reverse]
      unfold edge at hb
      rw [he'.2] at hb
      cases xs <;> simp_all
