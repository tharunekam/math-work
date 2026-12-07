import Mathlib

namespace Erdos132.FourthSpecialization

/-- The graph of the Frobenius map is the relevant additive subgroup
after the relative leading digits have been normalized. -/
def digitGraph {K : Type*} [CommRing K] (φ : K →+* K) : AddSubgroup (K × K) where
  carrier := {z | z.2 = φ z.1}
  zero_mem' := by change 0 = φ 0; rw [map_zero]
  add_mem' := by
    intro a b ha hb
    change a.2 = φ a.1 at ha
    change b.2 = φ b.1 at hb
    change a.2 + b.2 = φ (a.1 + b.1)
    rw [ha, hb, map_add]
  neg_mem' := by
    intro a ha
    change a.2 = φ a.1 at ha
    change -a.2 = φ (-a.1)
    rw [ha, map_neg]

theorem phase_action {K : Type*} [CommRing K] {φ : K →+* K} {a b u w : K}
    (hab : (a,b) ∈ digitGraph φ) (hu : φ u = w) :
    (u*a,w*b) ∈ digitGraph φ := by
  change b = φ a at hab
  change w*b = φ (u*a)
  rw [map_mul, hu, hab]

theorem field_size_cutoff {p c Δ : ℕ} (size : 2*c + 3 ≤ 3*p) (difference : 3*p ≤ Δ) :
    2*c+1 < Δ := by omega

def quartic {K : Type*} [CommRing K] (a x : K) : K := a*(x^2-1)^2+x^2

theorem quartic_at_fourth {K : Type*} [CommRing K] (a : K) {x : K} (hx : x^2 = -1) :
    quartic a x = 4*a-1 := by
  unfold quartic
  rw [hx]
  ring

theorem split_thirteen : (5 : ZMod 13)^2 = -1 ∧ quartic (36 : ZMod 13) 5 = 0 := by
  decide

#print axioms phase_action
#print axioms field_size_cutoff
#print axioms quartic_at_fourth
#print axioms split_thirteen

end Erdos132.FourthSpecialization
