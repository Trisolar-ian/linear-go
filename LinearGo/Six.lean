import LinearGo.Boundary

namespace LinearGo
open Cell

/-- General K_r winning proof at a Black turn. h is newest first and
includes the current board. Passes are logged but never banned.
An older repeat is a draw and therefore cannot occur in a win tree. -/
inductive Force (r : Nat) : List Board → Board → Bool → Prop
  | stop {h s} : 0 < area s → Force r h s true
  | pass {h s} : 0 < area s →
      (∀ t, Move W s t → t ∉ (s::h).take r → t ∉ s::h) →
      (∀ t, Move W s t → t ∉ (s::h).take r → Force r (t::s::h) t false) →
      Force r h s false
  | play {h s z flag} : Move B s z → z ∉ h →
      Force r (z::z::h) z true →
      (∀ t, Move W z t → t ∉ (z::h).take r → t ∉ z::h) →
      (∀ t, Move W z t → t ∉ (z::h).take r → Force r (t::z::h) t false) →
      Force r h s flag

/-- The boundary certificate uses a restricted strategy in which
Black always stops after a White pass. -/
theorem Trap.convert {r h s} (q : Trap r h s) :
    0 < area s ∧ ∀ t, Move W s t → t ∉ h.take r →
      t ∉ h ∧ Force r (t::h) t false := by
  induction q with
  | force f a m _ ih =>
    refine ⟨a,fun t w u => ⟨(m t w u).1,?_⟩⟩
    have g := ih t w u
    exact Force.play (m t w u).2.1 (m t w u).2.2 (.stop g.1)
      (fun x i j => (g.2 x i j).1) (fun x i j => (g.2 x i j).2)

/-- Compact representation of White's reply obligations. -/
def replies (s : Board) (h : List Board) :=
  (outcomes W s).filter (fun t => !(h.take 3).contains t)

theorem reply_mem {s h t} (m : Move W s t) (ne : t ∉ List.take 3 h) : t ∈ replies s h := by
  simp [replies,m.mem,ne]

theorem play3 {s h flag z} (m : Move B s z) (nz : z ∉ h)
    (ps : Force 3 (z::z::h) z true)
    (reply : ∀ t ∈ replies z (z::h), t ∉ z::h ∧ Force 3 (t::z::h) t false) :
    Force 3 h s flag :=
  .play m nz ps (fun t u v => (reply t (reply_mem u v)).1)
    (fun t u v => (reply t (reply_mem u v)).2)

theorem pass3 {s h} (a : 0 < area s)
    (reply : ∀ t ∈ replies s (s::h), t ∉ s::h ∧ Force 3 (t::s::h) t false) :
    Force 3 h s false :=
  .pass a (fun t u v => (reply t (reply_mem u v)).1)
    (fun t u v => (reply t (reply_mem u v)).2)
