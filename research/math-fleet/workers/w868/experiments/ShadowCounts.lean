module
prelude
public import Init

@[expose] public section
set_option autoImplicit false

namespace W868.NineteenFaces

/-- The counts distinguish active image edges, vertices and edges
of the critical shadow, and faces meeting its label set in two or three places. -/
structure ShadowCounts (m s e q r : Nat) : Prop where
  appearances : 2*s ≤ 2*q+3*r
  cover : m ≤ s+q
  density : 5*s ≤ 3*e+2
  constraints : e ≤ q+3*r

theorem shadow_edges {m s e q r : Nat} (h : ShadowCounts m s e q r) :
    7*m ≤ 12*(q+r)+2 := by
  obtain ⟨appearances, cover, density, constraints⟩ := h
  omega

theorem seventeen {m s e q r : Nat} (h : ShadowCounts m s e q r) (faces : q+r ≤ 17) :
    m ≤ 29 := by
  have bound := shadow_edges h
  omega

theorem eighteen {m s e q r : Nat} (h : ShadowCounts m s e q r) (faces : q+r ≤ 18) :
    m ≤ 31 := by
  have bound := shadow_edges h
  omega

/-- Both profiles saturate the number of available conflict edges.
The first also saturates all incidences of surviving labels, and the
second attains equality in the sharp density bound. -/
theorem thirty_one {s e q r : Nat} (h : ShadowCounts 31 s e q r) (faces : q+r ≤ 18) :
    (q = 8 ∧ r = 10 ∧ s = 23 ∧ e = 38) ∨
    (q = 9 ∧ r = 9 ∧ s = 22 ∧ e = 36) := by
  obtain ⟨appearances, cover, density, constraints⟩ := h
  omega

end W868.NineteenFaces

#print axioms W868.NineteenFaces.shadow_edges
#print axioms W868.NineteenFaces.seventeen
#print axioms W868.NineteenFaces.eighteen
#print axioms W868.NineteenFaces.thirty_one
