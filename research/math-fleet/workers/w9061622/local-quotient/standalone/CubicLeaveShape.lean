module

public import CubicLeaveCharacterization
import all CubicLeaveCharacterization

@[expose] public section

namespace Erdos552.HostCubic

/-- Two leave squares on 0–3 and 6–9, together with the edge 4–5 at
order ten or the two edges 4–10 and 5–10 at order eleven. -/
def leaveShape (n a b : Nat) : Prop :=
  (a < 4 ∧ b < 4 ∧ a % 2 ≠ b % 2) ∨
  (6 ≤ a ∧ a < 10 ∧ 6 ≤ b ∧ b < 10 ∧ a % 2 ≠ b % 2) ∨
  (if n = 10 then (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4)
   else ((a = 4 ∨ a = 5) ∧ b = 10) ∨ (a = 10 ∧ (b = 4 ∨ b = 5)))

def leaveEdge {V : Type} (E : V → V → Prop) (a b : V) : Prop :=
  a ≠ b ∧ ¬ ∃ z, E a z ∧ E b z

private theorem model_shape {n : Nat} (hn : n = 10 ∨ n = 11) (a b : Fin n) :
    leaveEdge canonicalEdge a b ↔ leaveShape n a.val b.val := by
  rcases hn with rfl | rfl
  · exact (by unfold leaveEdge canonicalEdge leaveShape; decide :
      ∀ a b : Fin 10, leaveEdge canonicalEdge a b ↔ leaveShape 10 a.val b.val) a b
  · exact (by unfold leaveEdge canonicalEdge leaveShape; decide :
      ∀ a b : Fin 11, leaveEdge canonicalEdge a b ↔ leaveShape 11 a.val b.val) a b

private def onSquare (a : Nat) : Prop := a < 4 ∨ 6 ≤ a ∧ a < 10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem model_degrees {n : Nat} (hn : n = 10 ∨ n = 11) (a : Fin n) :
    degreeThree canonicalEdge a ↔ onSquare a.val := by
  rcases hn with rfl | rfl
  · exact (by unfold degreeThree canonicalEdge onSquare; decide :
      ∀ a : Fin 10, degreeThree canonicalEdge a ↔ onSquare a.val) a
  · exact (by unfold degreeThree canonicalEdge onSquare; decide :
      ∀ a : Fin 11, degreeThree canonicalEdge a ↔ onSquare a.val) a

private theorem push_degree {U V : Type} {A : U → U → Prop} {E : V → V → Prop}
    (f : U → V) (inj : Injective f) (onto : ∀ v, ∃ u, f u = v)
    (edges : ∀ u w, E (f u) (f w) ↔ A u w) (i : U) :
    degreeThree E (f i) ↔ degreeThree A i := by
  constructor
  · rintro ⟨a,b,c,hab,hac,hbc,h⟩
    obtain ⟨a,rfl⟩ := onto a
    obtain ⟨b,rfl⟩ := onto b
    obtain ⟨c,rfl⟩ := onto c
    refine ⟨a,b,c,fun e => hab (congrArg f e),fun e => hac (congrArg f e),
      fun e => hbc (congrArg f e),?_⟩
    intro v
    rw [← edges, h]
    exact or_congr ⟨fun e => inj e,congrArg f⟩
      (or_congr ⟨fun e => inj e,congrArg f⟩ ⟨fun e => inj e,congrArg f⟩)
  · rintro ⟨a,b,c,hab,hac,hbc,h⟩
    refine ⟨f a,f b,f c,fun e => hab (inj e),fun e => hac (inj e),fun e => hbc (inj e),?_⟩
    intro v
    obtain ⟨u,rfl⟩ := onto v
    rw [edges,h]
    exact or_congr ⟨congrArg f,fun e => inj e⟩
      (or_congr ⟨congrArg f,fun e => inj e⟩ ⟨congrArg f,fun e => inj e⟩)

private theorem transport_leave {U V : Type} {A : U → U → Prop} {E : V → V → Prop}
    (f : U → V) (inj : Injective f) (onto : ∀ v, ∃ u, f u = v)
    (edges : ∀ u w, E (f u) (f w) ↔ A u w) (a b : U) :
    leaveEdge E (f a) (f b) ↔ leaveEdge A a b := by
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨fun eq => ne (congrArg f eq), ?_⟩
    rintro ⟨x,hx,hy⟩
    exact h ⟨f x,(edges _ _).2 hx,(edges _ _).2 hy⟩
  · rintro ⟨ne,h⟩
    refine ⟨fun eq => ne (inj eq), ?_⟩
    rintro ⟨v,hv,hw⟩
    obtain ⟨x,rfl⟩ := onto v
    exact h ⟨x,(edges _ _).1 hv,(edges _ _).1 hw⟩

/-- In any host with a degree-three leave-square component, the full
zero-codegree graph has exactly the edges specified by `leaveShape`. -/
theorem cubic_full_leave {V : Type} (E : V → V → Prop)
    (symm : ∀ a b, E a b → E b a) (loopless : ∀ a, ¬ E a a) (sq : SquareFree E)
    (core : Fin 4 → V) (inj : Injective core) (closed : wholeLeave E core)
    (degree : ∀ i, degreeThree E (core i)) :
    ∃ n, (n = 10 ∨ n = 11) ∧ ∃ f : Fin n → V, Injective f ∧ (∀ v, ∃ i, f i = v) ∧
        (∀ i j, E (f i) (f j) ↔ CubicCycleBoundary.edge i.val j.val = true) ∧
        (∀ i, degreeThree E (f i) ↔ i.val < 4 ∨ 6 ≤ i.val ∧ i.val < 10) ∧
        ∀ i j, leaveEdge E (f i) (f j) ↔ leaveShape n i.val j.val := by
  have result : ∃ n, (n = 10 ∨ n = 11) ∧ IsModel E n := by
    rcases cubic_leave_cycle_is_model E symm loopless sq core inj closed degree with h | h
    · exact ⟨10,Or.inl rfl,h⟩
    · exact ⟨11,Or.inr rfl,h⟩
  obtain ⟨n,hn,f,hi,hs,he⟩ := result
  refine ⟨n,hn,f,hi,hs,he,fun i => ?_,fun i j => ?_⟩
  · exact (push_degree (A := canonicalEdge) f hi hs he i).trans (model_degrees hn i)
  · exact (transport_leave (A := canonicalEdge) f hi hs he i j).trans (model_shape hn i j)

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.cubic_full_leave
