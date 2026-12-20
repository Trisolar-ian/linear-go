import LinearGo.Six
namespace LinearGo
open Cell
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private theorem node0 : Force 3 [[E,B,E,B,W,E],[E,B,E,B,E,E],[E,B,W,E,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,E,B,W,E] false := by
  apply play3 (z := [E,B,E,B,E,B]) ⟨[W,B,E,B,E],[],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,E,B,E,B] [[E,B,E,B,E,B],[E,B,E,B,W,E],[E,B,E,B,E,E],[E,B,W,E,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [] by decide]
  simp

private theorem node1 : Force 3 [[E,B,E,B,E,W],[E,B,E,B,E,E],[E,B,W,E,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,E,B,E,W] false := by
  apply play3 (z := [E,B,E,B,B,E]) ⟨[B,E,B,E],[W],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,E,B,B,E] [[E,B,E,B,B,E],[E,B,E,B,E,W],[E,B,E,B,E,E],[E,B,W,E,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [] by decide]
  simp

private theorem node2 : Force 3 [[E,B,W,E,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,W,E,E,E] false := by
  apply play3 (z := [E,B,E,B,E,E]) ⟨[W,B,E],[E,E],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,E,B,E,E] [[E,B,E,B,E,E],[E,B,W,E,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [[E,B,E,B,W,E],[E,B,E,B,E,W]] by decide]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl
  · exact ⟨by decide,node0⟩
  · exact ⟨by decide,node1⟩

private theorem node3 : Force 3 [[E,W,B,E,B,E],[E,E,B,E,B,E],[W,W,E,W,B,E],[W,W,E,W,B,E],[W,W,E,W,E,W],[W,E,B,W,E,W],[W,E,E,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,W,B,E,B,E] false := by
  apply play3 (z := [B,E,B,E,B,E]) ⟨[],[W,B,E,B,E],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [B,E,B,E,B,E] [[B,E,B,E,B,E],[E,W,B,E,B,E],[E,E,B,E,B,E],[W,W,E,W,B,E],[W,W,E,W,B,E],[W,W,E,W,E,W],[W,E,B,W,E,W],[W,E,E,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [] by decide]
  simp

private theorem node4 : Force 3 [[W,E,B,E,B,E],[E,E,B,E,B,E],[W,W,E,W,B,E],[W,W,E,W,B,E],[W,W,E,W,E,W],[W,E,B,W,E,W],[W,E,E,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [W,E,B,E,B,E] false := by
  apply play3 (z := [E,B,B,E,B,E]) ⟨[W],[B,E,B,E],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,B,E,B,E] [[E,B,B,E,B,E],[W,E,B,E,B,E],[E,E,B,E,B,E],[W,W,E,W,B,E],[W,W,E,W,B,E],[W,W,E,W,E,W],[W,E,B,W,E,W],[W,E,E,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [] by decide]
  simp

private theorem node5 : Force 3 [[W,W,E,W,B,E],[W,W,E,W,B,E],[W,W,E,W,E,W],[W,E,B,W,E,W],[W,E,E,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [W,W,E,W,B,E] true := by
  apply play3 (z := [E,E,B,E,B,E]) ⟨[W,W],[W,B,E],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,E,B,E,B,E] [[E,E,B,E,B,E],[W,W,E,W,B,E],[W,W,E,W,B,E],[W,W,E,W,E,W],[W,E,B,W,E,W],[W,E,E,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [[W,E,B,E,B,E],[E,W,B,E,B,E]] by decide]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl
  · exact ⟨by decide,node4⟩
  · exact ⟨by decide,node3⟩

private theorem node6 : Force 3 [[W,W,E,W,E,W],[W,E,B,W,E,W],[W,E,E,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [W,W,E,W,E,W] false := by
  apply play3 (z := [W,W,E,W,B,E]) ⟨[W,E,W,W],[W],rfl,rfl,rfl⟩ (by decide) (node5)
  rw [show replies [W,W,E,W,B,E] [[W,W,E,W,B,E],[W,W,E,W,E,W],[W,E,B,W,E,W],[W,E,E,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [] by decide]
  simp

private theorem node7 : Force 3 [[W,E,B,W,E,W],[W,E,B,W,E,W],[W,E,E,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [W,E,B,W,E,W] true := by
  apply play3 (z := [W,E,B,E,B,E]) ⟨[W,B,E,W],[W],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [W,E,B,E,B,E] [[W,E,B,E,B,E],[W,E,B,W,E,W],[W,E,B,W,E,W],[W,E,E,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [] by decide]
  simp

private theorem node8 : Force 3 [[W,E,E,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [W,E,E,W,E,W] false := by
  apply play3 (z := [W,E,B,W,E,W]) ⟨[E,W],[W,E,W],rfl,rfl,rfl⟩ (by decide) (node7)
  rw [show replies [W,E,B,W,E,W] [[W,E,B,W,E,W],[W,E,E,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [[W,W,E,W,E,W]] by decide]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · exact ⟨by decide,node6⟩

private theorem node9 : Force 3 [[E,B,B,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,B,W,E,W] true := by
  apply play3 (z := [E,B,B,E,B,E]) ⟨[W,B,B,E],[W],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,B,E,B,E] [[E,B,B,E,B,E],[E,B,B,W,E,W],[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [] by decide]
  simp

private theorem node10 : Force 3 [[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,E,W,E,W] false := by
  apply play3 (z := [E,B,B,W,E,W]) ⟨[B,E],[W,E,W],rfl,rfl,rfl⟩ (by decide) (node9)
  rw [show replies [E,B,B,W,E,W] [[E,B,B,W,E,W],[E,B,E,W,E,W],[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [[W,E,E,W,E,W]] by decide]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · exact ⟨by decide,node8⟩

private theorem node11 : Force 3 [[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,E,W,E,E] false := by
  apply play3 (z := [E,B,E,W,B,E]) ⟨[W,E,B,E],[E],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,E,W,B,E] [[E,B,E,W,B,E],[E,B,E,W,E,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [[E,B,E,W,E,W]] by decide]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · exact ⟨by decide,node10⟩

private theorem node12 : Force 3 [[E,B,B,W,E,E],[E,B,B,E,B,B],[E,B,B,W,E,B],[E,B,B,E,E,B],[E,B,B,W,W,E],[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,B,W,E,E] false := by
  apply play3 (z := [E,B,B,E,B,E]) ⟨[W,B,B,E],[E],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,B,E,B,E] [[E,B,B,E,B,E],[E,B,B,W,E,E],[E,B,B,E,B,B],[E,B,B,W,E,B],[E,B,B,E,E,B],[E,B,B,W,W,E],[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [] by decide]
  simp

private theorem node13 : Force 3 [[E,B,B,W,E,B],[E,B,B,E,E,B],[E,B,B,W,W,E],[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,B,W,E,B] false := by
  apply play3 (z := [E,B,B,E,B,B]) ⟨[W,B,B,E],[B],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,B,E,B,B] [[E,B,B,E,B,B],[E,B,B,W,E,B],[E,B,B,E,E,B],[E,B,B,W,W,E],[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [[E,B,B,W,E,E]] by decide]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · exact ⟨by decide,node12⟩

private theorem node14 : Force 3 [[E,B,B,W,W,E],[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,B,W,W,E] false := by
  apply play3 (z := [E,B,B,E,E,B]) ⟨[W,W,B,B,E],[],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,B,E,E,B] [[E,B,B,E,E,B],[E,B,B,W,W,E],[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [[E,B,B,W,E,B]] by decide]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · exact ⟨by decide,node13⟩

private theorem node15 : Force 3 [[E,B,B,B,W,E],[E,B,B,B,E,E],[E,B,B,E,W,W],[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,B,B,W,E] false := by
  apply play3 (z := [E,B,B,B,E,B]) ⟨[W,B,B,B,E],[],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,B,B,E,B] [[E,B,B,B,E,B],[E,B,B,B,W,E],[E,B,B,B,E,E],[E,B,B,E,W,W],[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [] by decide]
  simp

private theorem node16 : Force 3 [[E,B,B,B,E,W],[E,B,B,B,E,E],[E,B,B,E,W,W],[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,B,B,E,W] false := by
  apply play3 (z := [E,B,B,B,B,E]) ⟨[B,B,B,E],[W],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,B,B,B,E] [[E,B,B,B,B,E],[E,B,B,B,E,W],[E,B,B,B,E,E],[E,B,B,E,W,W],[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [] by decide]
  simp

private theorem node17 : Force 3 [[E,B,B,E,W,W],[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,B,E,W,W] false := by
  apply play3 (z := [E,B,B,B,E,E]) ⟨[B,B,E],[W,W],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,B,B,E,E] [[E,B,B,B,E,E],[E,B,B,E,W,W],[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [[E,B,B,B,W,E],[E,B,B,B,E,W]] by decide]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl
  · exact ⟨by decide,node15⟩
  · exact ⟨by decide,node16⟩

private theorem node18 : Force 3 [[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,E,E,W,E] false := by
  apply play3 (z := [E,B,B,E,W,E]) ⟨[B,E],[E,W,E],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,B,E,W,E] [[E,B,B,E,W,E],[E,B,E,E,W,E],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [[E,B,B,W,W,E],[E,B,B,E,W,W]] by decide]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl
  · exact ⟨by decide,node14⟩
  · exact ⟨by decide,node17⟩

private theorem node19 : Force 3 [[E,B,W,E,B,E],[E,B,E,E,B,E],[E,B,E,E,E,W],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,W,E,B,E] false := by
  apply play3 (z := [E,B,E,B,B,E]) ⟨[W,B,E],[B,E],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,E,B,B,E] [[E,B,E,B,B,E],[E,B,W,E,B,E],[E,B,E,E,B,E],[E,B,E,E,E,W],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [] by decide]
  simp

private theorem node20 : Force 3 [[E,B,E,W,B,E],[E,B,E,E,B,E],[E,B,E,E,E,W],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,E,W,B,E] false := by
  apply play3 (z := [E,B,B,E,B,E]) ⟨[B,E],[W,B,E],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,B,E,B,E] [[E,B,B,E,B,E],[E,B,E,W,B,E],[E,B,E,E,B,E],[E,B,E,E,E,W],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [] by decide]
  simp

private theorem node21 : Force 3 [[E,B,E,E,E,W],[E,B,E,E,E,E],[E,E,E,E,E,E]] [E,B,E,E,E,W] false := by
  apply play3 (z := [E,B,E,E,B,E]) ⟨[E,E,B,E],[W],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,E,E,B,E] [[E,B,E,E,B,E],[E,B,E,E,E,W],[E,B,E,E,E,E],[E,E,E,E,E,E]] = [[E,B,W,E,B,E],[E,B,E,W,B,E]] by decide]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl
  · exact ⟨by decide,node19⟩
  · exact ⟨by decide,node20⟩

private theorem node22 : Force 3 [[E,E,E,E,E,E]] [E,E,E,E,E,E] false := by
  apply play3 (z := [E,B,E,E,E,E]) ⟨[E],[E,E,E,E],rfl,rfl,rfl⟩ (by decide) (Force.stop (by decide))
  rw [show replies [E,B,E,E,E,E] [[E,B,E,E,E,E],[E,E,E,E,E,E]] = [[E,B,W,E,E,E],[E,B,E,W,E,E],[E,B,E,E,W,E],[E,B,E,E,E,W]] by decide]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨by decide,node2⟩
  · exact ⟨by decide,node11⟩
  · exact ⟨by decide,node18⟩
  · exact ⟨by decide,node21⟩

theorem sixBlack : Force 3 [blank 6] (blank 6) false := node22
end LinearGo
