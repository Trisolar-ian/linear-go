import LinearGo.SixProof
namespace LinearGo
open Cell

theorem Move.changes {s t c} (m : Move c s t) (hc : c ≠ E) : t ≠ s := by
  obtain ⟨l,r,rfl,_,rfl⟩ := m
  intro e
  have q := congrArg (List.drop l.length) e
  unfold put at q
  rw [List.drop_append,List.drop_append] at q
  have f : (ray c l).1.reverse.drop l.length = [] := List.drop_eq_nil_of_le (by simp [ray_len])
  have g : l.reverse.drop l.length = [] := List.drop_eq_nil_of_le (by simp)
  rw [f,g] at q
  simp [ray_len] at q
  exact hc q.1

theorem Force.two {h s flag} (win : Force 2 h s flag) :
    ∀ p, (h = [s] ∧ p = s ∨ ∃ l, h = s::p::l) →
      (flag = true ∧ 0 < area s) ∨ Wins (fun z => 0 < area z) h p s := by
  induction win with
  | stop a => exact fun _ _ => .inl ⟨rfl,a⟩
  | @pass h s a fresh _ ih =>
    intro p ok
    have hd : ∃ l, h = s::l := by
      rcases ok with ⟨rfl,_⟩|⟨l,rfl⟩ <;> exact ⟨_,rfl⟩
    obtain ⟨l,rfl⟩ := hd
    right
    apply Wins.pass a
    · intro t m
      have q := fresh t m (by simp [m.changes (by decide)])
      simpa using q
    · intro t m
      have q := ih t m (by simp [m.changes (by decide)]) s (.inr ⟨_,rfl⟩)
      exact q.resolve_left (by simp)
  | @play h s z flag m new _ fresh _ ip ih =>
    intro p ok
    have hp : p ∈ h := by rcases ok with ⟨rfl,rfl⟩|⟨l,rfl⟩ <;> simp
    have hd : ∃ l, h = s::l := by
      rcases ok with ⟨rfl,_⟩|⟨l,rfl⟩ <;> exact ⟨_,rfl⟩
    obtain ⟨l,rfl⟩ := hd
    right
    apply Wins.stone m (fun e => new (e.symm ▸ hp)) new
    · intro na
      have q := ip z (.inr ⟨_,rfl⟩)
      exact q.resolve_left (fun e => na e.2)
    · intro t u ne; exact fresh t u (by simp [u.changes (by decide),ne])
    · intro t u ne
      have q := ih t u (by simp [u.changes (by decide),ne]) z (.inr ⟨_,rfl⟩)
      exact q.resolve_left (by simp)

/-- The starting player cannot force a win. The same statement after
an opening pass holds with colours renamed and two copies of the empty
board. Passing again would score zero. -/
theorem draw (n : Nat) (hn : 5 ≤ n) :
    (¬ Force 2 [blank n] (blank n) false) ∧
    (¬ Force 2 [blank n, blank n] (blank n) true) := by
  constructor
  · intro h
    exact simpleKo n hn ((h.two _ (.inl ⟨rfl,rfl⟩)).resolve_left (by simp))
  · intro h
    rcases h.two (blank n) (.inr ⟨[],rfl⟩) with e|e
    · exact standard _ (by simp [blank]) e.2
    · exact whiteHolds standard hn e

theorem separation : (¬ Force 2 [blank 6] (blank 6) false) ∧
    Force 3 [blank 6] (blank 6) false := ⟨(draw 6 (by decide)).1, sixBlack⟩

/-- Same boundary family, with Black about to pass. -/
theorem largeKo (k r : Nat) (hr : 3 ≤ r) (h : List Board) :
    Force r (pos k E W E :: old h) (pos k E W E) false := by
  have g := (boundaryTrap k r hr h).convert
  exact .pass g.1 (fun t m n => (g.2 t m n).1) (fun t m n => (g.2 t m n).2)

end LinearGo

namespace LinearGo
open Cell
theorem initialWall (k : Nat) :
    Clean (pos k E W E) ∧ Live (pos k E W E) := by
  have m : Move W (pos k E E E) (pos k E W E) := ⟨[E],E::wall k,rfl,rfl,rfl⟩
  constructor
  · apply m.clean (by decide)
    intro l r e
    have h : W ∈ pos k E E E := by rw [e];simp
    simp [pos,wall,run] at h
  · apply m.live (by decide)
    have f : ∀ j l r, run B j [E] = l ++ B::r → lib r = true := by
      intro j; induction j with
      | zero =>
        intro l r e
        cases l <;> simp at e
      | succ j ih =>
        intro l r e
        cases l with
        | nil => simp at e; rw [← e,lib_b];rfl
        | cons x xs => simp at e;exact ih _ _ e.2
    intro l r e
    right
    unfold pos at e
    generalize l.reverse = u at e
    cases u <;> simp at e
    rename_i u
    rcases e with ⟨_,e⟩
    cases u <;> simp at e
    rename_i u
    rcases e with ⟨_,e⟩
    cases u <;> simp at e
    exact f (k+2) _ r e.2

theorem smallKo (k : Nat) (h : List Board) :
    ¬ Force 2 (pos k E W E :: old (wall k::h)) (pos k E W E) false := by
  intro win
  have g := win.two (pos k E E E) (.inr ⟨old h,rfl⟩)
  exact protectedEnd standard (g.resolve_left (by simp)) (initialWall k).1 (initialWall k).2
    (.free 0 (wall k) (by intro h;contradiction))

theorem boundarySeparation (k r : Nat) (hr : 3 ≤ r) (h : List Board) :
    let s := pos k E W E
    let history := s :: old (wall k::h)
    (¬ Force 2 history s false) ∧ Force r history s false :=
  ⟨smallKo k h,largeKo k r hr (wall k::h)⟩
end LinearGo
