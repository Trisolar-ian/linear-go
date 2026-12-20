import LinearGo.Opening
namespace LinearGo
open Cell

/-- A sufficient black win certificate at White's turn, with the current
board at the head of history. Black answers a pass by ending the game.
All Black placements in this certificate must be fresh. -/
inductive Trap (r : Nat) : List Board → Board → Prop
  | force {h s} (f : Board → Board) : 0 < area s →
    (∀ t, Move W s t → t ∉ h.take r → t ∉ h ∧ Move B t (f t) ∧ f t ∉ t::h) →
    (∀ t, Move W s t → t ∉ h.take r → Trap r (f t::t::h) (f t)) →
    Trap r h s

def choices (l : Board) : Board → List Board
  | [] => []
  | x::t =>
    let rest := choices (x::l) t
    if x == E && ((ray W l).2 || (ray W t).2) then put W l t :: rest else rest

theorem Move.choices {s z} (m : Move W s z) : z ∈ LinearGo.choices [] s := by
  obtain ⟨l,r,rfl,h,rfl⟩ := m
  suffices ∀ a b : Board, l = a.reverse ++ b →
      put W l r ∈ LinearGo.choices b (a ++ E::r) by
    exact this l.reverse [] (by simp)
  intro a
  induction a with
  | nil =>
    intro b e; simp at e; subst b
    simp only [List.nil_append,LinearGo.choices,h]
    simp
  | cons x xs ih =>
    intro b e
    have q := ih (x::b) (by simpa using e)
    rw [List.cons_append, LinearGo.choices]
    split <;> simp [q]

/-- A fixed three-point prefix and a black wall with a free end. -/
def wall (k : Nat) := run B (k+2) [E]
def pos (k : Nat) (a b c : Cell) := a::b::c::wall k

theorem wallSkip (k : Nat) (l : Board) (h : lib l = true) :
    choices l (wall k) = [] := by
  have step : ∀ j (acc : Board), choices acc (run B j [E]) =
      choices (run B j acc) [E] := by
    intro j; induction j with
    | zero => intro; rfl
    | succ j ih =>
      intro acc
      change choices (B::acc) (run B j [E]) = _
      rw [ih];simp [run,List.replicate_succ']
  unfold wall
  rw [step]
  obtain ⟨j,t,rfl,ht⟩ := decomp B l
  rw [lib_b] at h
  cases t with
  | nil => contradiction
  | cons x u =>
    cases x with
    | W => contradiction
    | B => simp at ht
    | E =>
      have add : ∀ i, run B i (run B j (E::u)) = run B (i+j) (E::u) := by
        intro i; induction i with
        | zero => simp
        | succ i ih => rw [Nat.succ_add,run_s,run_s B (i+j),ih]
      rw [add,Nat.succ_add]
      have eq := ray_gap (c:=W) (by decide : B ≠ E) (k+1+j) u
      rw [choices,eq];rfl

theorem wallRay (k) : ray W (wall k) = (wall k,false) :=
  ray_gap (by decide : B ≠ E) (k+1) []

theorem wallScore (k) (q) :
    areaAux B q (wall k) = (q : Int) + k + 3 := by
  have h : ∀ n, areaAux B 0 (run B n [E]) = (n : Int)+1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [areaAux,sideValue,ih];omega
  unfold wall
  rw [run_s,areaAux,h];simp [sideValue];omega
  all_goals simp
theorem wallArea (k) (q : Nat) (c : Cell) :
    areaAux c q (wall k) = (if c=E ∨ c=B then (q : Int) else 0) + k + 3 := by
  change areaAux c q (B :: run B (k+1) [E]) = _
  have h : areaAux B 0 (run B (k+1) [E]) = (k : Int)+2 := by
    clear c q
    induction k with
    | zero => rfl
    | succ k ih => rw [run_s,areaAux,ih] <;> simp [sideValue] <;> omega
  rw [areaAux,h] <;> simp [sideValue] <;> omega

theorem rayBw (k) : ray W (B::wall k) = (B::wall k,false) :=
  ray_gap (by decide : B ≠ E) (k+2) []
theorem rayBBw (k) : ray W (B::B::wall k) = (B::B::wall k,false) :=
  ray_gap (by decide : B ≠ E) (k+3) []

theorem initialChoices (k : Nat) :
    choices [] (pos k E W E) = [pos k W W E,pos k E W W] := by
  simp only [put,pos, choices,wallSkip k [E,W,E] rfl,wallRay]
  rfl

theorem nextChoices (k : Nat) :
    choices [] (pos k E E B) = [pos k W E B,pos k E W B] := by
  simp only [put,pos,choices,wallSkip k [B,E,E] rfl,rayBw]
  rfl

theorem onlyKo (k : Nat) : choices [] (pos k B E B) = [pos k E W B] := by
  simp only [put,pos,choices,wallSkip k [B,E,B] rfl,rayBw];rfl
theorem afterThree (k : Nat) :
    choices [] (pos k B E E) = [pos k E W E,pos k B E W] := by
  simp only [put,pos,choices,wallSkip k [E,E,B] rfl,wallRay];rfl
theorem remaining (k : Nat) :
    choices [] (pos k B B E) = [pos k E E W] := by
  simp only [put,pos,choices,wallSkip k [E,B,B] rfl,wallRay];rfl
theorem doneLeft (k : Nat) : choices [] (pos k E B B) = [] := by
  simp only [pos,choices,wallSkip k [B,B,E] rfl,rayBBw];rfl
theorem doneRight (k : Nat) : choices [] (pos k E B E) = [] := by
  simp only [put,pos,choices,wallSkip k [E,B,E] rfl,wallRay];rfl

theorem blackWall (k : Nat) : ray B (wall k) = (wall k,true) :=
  ray_gap (by decide : B ≠ E) (k+1) []
theorem blackBw (k : Nat) : ray B (B::wall k) = (B::wall k,true) :=
  ray_gap (by decide : B ≠ E) (k+2) []
theorem blackWE (k : Nat) : ray B (W::E::wall k) = (W::E::wall k,false) := rfl
theorem blackWw (k : Nat) : ray B (W::wall k) = (E::wall k,true) := rfl

theorem b1 (k) : Move B (pos k W W E) (pos k E E B) :=
  ⟨[W,W],wall k,rfl,rfl,by simp only [put,blackWall];rfl⟩
theorem b2 (k) : Move B (pos k E W W) (pos k B E E) :=
  ⟨[],W::W::wall k,rfl,rfl,rfl⟩
theorem b3 (k) : Move B (pos k W E B) (pos k E B B) :=
  ⟨[W],B::wall k,rfl,rfl,by simp only [put,blackBw];rfl⟩
theorem b4 (k) : Move B (pos k E W B) (pos k B E B) :=
  ⟨[],W::B::wall k,rfl,rfl,rfl⟩
theorem b5 (k) : Move B (pos k B E W) (pos k B B E) :=
  ⟨[B],W::wall k,rfl,rfl,rfl⟩
theorem b6 (k) : Move B (pos k E E W) (pos k E B E) :=
  ⟨[E],W::wall k,rfl,rfl,rfl⟩

def old (h : List Board) := h.map (fun x => E::E::E::x)

theorem inThree {s a b : Board} {hs : List Board} {r : Nat}
    (hr : 3 ≤ r) : s ∈ (a::b::s::hs).take r := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm]; simp

theorem inTwo {s a : Board} {hs : List Board} {r : Nat}
    (hr : 3 ≤ r) : s ∈ (a::s::hs).take r := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm]; simp

theorem ended {k r h a b c} (hh : choices [] (pos k a b c) = [])
    (e : 0 < area (pos k a b c)) : Trap r h (pos k a b c) := by
  apply Trap.force id e <;> intro t m _ <;> have u := m.choices <;> simp [hh] at u

theorem leftLine (k r : Nat) (hr : 3 ≤ r) (h : List Board) :
    Trap r (pos k E E B :: pos k W W E :: pos k E W E :: pos k E W E :: old h)
      (pos k E E B) := by
  apply Trap.force (fun t => if t = pos k W E B then pos k E B B else pos k B E B)
  · simp [area,pos,areaAux,wallArea,sideValue];omega
  · intro t m _
    have u := m.choices
    simp [nextChoices] at u
    rcases u with rfl|rfl
    · simp [old,pos]; exact b3 k
    · simp [old,pos]; exact b4 k
  · intro t m _
    have u := m.choices
    simp [nextChoices] at u
    rcases u with rfl|rfl
    · rw [ite_eq_left rfl]; apply ended (doneLeft k)
      simp [area,pos,areaAux,wallArea,sideValue];omega
    · rw [ite_eq_right (by simp [pos])]
      apply Trap.force id
      · simp [area,pos,areaAux,wallArea,sideValue];omega
      all_goals
        intro t m ne
        have a := m.choices
        rw [onlyKo,List.mem_singleton] at a;subst t
        exact (ne (inTwo hr)).elim

theorem rightLine (k r : Nat) (hr : 3 ≤ r) (h : List Board) :
    Trap r (pos k B E E :: pos k E W W :: pos k E W E :: pos k E W E :: old h)
      (pos k B E E) := by
  apply Trap.force (fun _ => pos k B B E)
  · simp [area,pos,areaAux,wallArea,sideValue];omega
  · intro t m ne
    have u := m.choices
    simp [afterThree] at u
    rcases u with rfl|rfl
    · exact (ne (inThree hr)).elim
    · simp [old,pos];exact b5 k
  · intro t m ne
    have u := m.choices
    simp [afterThree] at u
    rcases u with rfl|rfl
    · exact (ne (inThree hr)).elim
    · apply Trap.force (fun _ => pos k E B E)
      · simp [area,pos,areaAux,wallArea,sideValue];omega
      · intro t m _
        have a := m.choices
        rw [remaining,List.mem_singleton] at a;subst t
        simp [old,pos];exact b6 k
      · intro t m _
        have a := m.choices
        rw [remaining,List.mem_singleton] at a;subst t
        apply ended (doneRight k)
        simp [area,pos,areaAux,wallArea,sideValue];omega

/-- n = k+6. Before White's second-point stone and Black's pass, all
three leftmost points were vacant. The remaining history is arbitrary. -/
theorem boundaryTrap (k r : Nat) (hr : 3 ≤ r) (h : List Board) :
    Trap r (pos k E W E :: pos k E W E :: old h) (pos k E W E) := by
  apply Trap.force (fun t => if t = pos k W W E then pos k E E B else pos k B E E)
  · simp [area,pos,areaAux,wallArea,sideValue];omega
  · intro t m _
    have u := m.choices
    simp [initialChoices] at u
    rcases u with rfl|rfl
    · simp [old,pos];exact b1 k
    · simp [old,pos];exact b2 k
  · intro t m _
    have u := m.choices
    simp [initialChoices] at u
    rcases u with rfl|rfl
    · rw [ite_eq_left rfl];exact leftLine k r hr h
    · rw [ite_eq_right (by simp [pos])];exact rightLine k r hr h

theorem threePly (k : Nat) :
    Move W (pos k E W E) (pos k E W W) ∧
    Move B (pos k E W W) (pos k B E E) ∧
    Move W (pos k B E E) (pos k E W E) ∧
    pos k E W E ∉ [pos k B E E, pos k E W W] := by
  exact ⟨⟨[W,E],wall k,rfl,rfl,by simp only [put,wallRay];rfl⟩,
    b2 k, ⟨[B],E::wall k,rfl,rfl,rfl⟩,by simp [pos]⟩
end LinearGo
