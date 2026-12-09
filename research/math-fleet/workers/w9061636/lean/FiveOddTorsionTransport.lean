import FivePowerTorsion
import Mathlib.Algebra.Ring.Parity
import Lean.Elab.Tactic.Omega

namespace BealCM.FiveFibre.LocalizedTorsion
noncomputable section

/-- A two-torsion kernel gives injectivity on every odd torsion subgroup,
without requiring surjectivity on the ambient groups. -/
theorem odd_torsion_map_injective {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (kernel_square : ∀ x, f x = 1 → x ^ 2 = 1)
    (p : ℕ) (odd : Odd p) :
    Function.Injective (torsionMap f p) := by
  intro x y equal
  have same : f x.val = f y.val := congrArg Subtype.val equal
  let z := x.val / y.val
  have image : f z = 1 := by simp only [z, map_div, same, div_self]
  have square : z ^ 2 = 1 := kernel_square z image
  have power : z ^ p = 1 := by
    simp only [z, div_pow, x.property, y.property, div_self]
  obtain ⟨n, hn⟩ := odd
  have exponent : p = 2 * n + 1 := by omega
  have one : z = 1 := by
    calc
      z = (z ^ 2) ^ n * z := by rw [square]; simp
      _ = z ^ p := by rw [exponent, pow_add, pow_mul, pow_one]
      _ = 1 := power
  exact Subtype.ext (div_eq_one.mp one)

variable {G H C : Type*} [CommGroup G] [CommGroup H] [CommGroup C]
    (f : G →* H) (s : G →* C)
    (kernel_square : ∀ x, f x = 1 → x ^ 2 = 1)
    (p : ℕ) (odd : Odd p)
    (generic_action : H →* H) (closed_action : C →* C)
    (transport : ∀ x : G, ∃ y : G,
      f y = generic_action (f x) ∧ s y = closed_action (s x))

/-- Raising a transported representative to p+1 removes its possible
two-torsion ambiguity and preserves both of its order-p fibre classes. -/
theorem odd_torsion_transport_exists (x : powerTorsion G p) :
    ∃ y : powerTorsion G p,
      f y.val = generic_action (f x.val) ∧
      s y.val = closed_action (s x.val) := by
  obtain ⟨z, generic_image, closed_image⟩ := transport x.val
  have generic_power : generic_action (f x.val) ^ p = 1 := by
    rw [← map_pow, ← map_pow, x.property, map_one, map_one]
  have closed_power : closed_action (s x.val) ^ p = 1 := by
    rw [← map_pow, ← map_pow, x.property, map_one, map_one]
  have image : f (z ^ p) = 1 := by rw [map_pow, generic_image, generic_power]
  have square : (z ^ p) ^ 2 = 1 := kernel_square (z ^ p) image
  obtain ⟨n, hn⟩ := odd
  have exponent : p + 1 = 2 * (n + 1) := by omega
  have power : (z ^ (p + 1)) ^ p = 1 := by
    calc
      (z ^ (p + 1)) ^ p = (z ^ p) ^ (p + 1) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = ((z ^ p) ^ 2) ^ (n + 1) := by rw [exponent, pow_mul]
      _ = 1 := by rw [square, one_pow]
  refine ⟨⟨z ^ (p + 1), power⟩, ?_, ?_⟩
  · change f (z ^ (p + 1)) = generic_action (f x.val)
    rw [map_pow, generic_image, pow_succ, generic_power, one_mul]
  · change s (z ^ (p + 1)) = closed_action (s x.val)
    rw [map_pow, closed_image, pow_succ, closed_power, one_mul]

/-- The actual two fibre images determine a homomorphism on odd torsion. -/
def oddTorsionTransport : powerTorsion G p →* powerTorsion G p := by
  classical
  let image := fun x : powerTorsion G p =>
    Classical.choose
      (odd_torsion_transport_exists f s kernel_square p odd
        generic_action closed_action transport x)
  have projection (x : powerTorsion G p) :
      f (image x).val = generic_action (f x.val) :=
    (Classical.choose_spec
      (odd_torsion_transport_exists f s kernel_square p odd
        generic_action closed_action transport x)).1
  have injective := odd_torsion_map_injective f kernel_square p odd
  refine
    { toFun := image
      map_one' := ?_
      map_mul' := ?_ }
  · apply injective
    apply Subtype.ext
    change f (image 1).val = f 1
    simp only [projection, map_one]
  · intro x y
    apply injective
    apply Subtype.ext
    change f (image (x * y)).val = f ((image x).val * (image y).val)
    rw [projection]
    change generic_action (f (x.val * y.val)) =
      f ((image x).val * (image y).val)
    simp only [map_mul, projection]

theorem odd_torsion_transport_generic (x : powerTorsion G p) :
    f ((oddTorsionTransport f s kernel_square p odd
      generic_action closed_action transport x).val) =
        generic_action (f x.val) :=
  (Classical.choose_spec
    (odd_torsion_transport_exists f s kernel_square p odd
      generic_action closed_action transport x)).1

/-- Specialization intertwines the constructed odd-torsion action
with the actual closed-fibre action. -/
theorem odd_torsion_transport_specialization (x : powerTorsion G p) :
    torsionMap s p
        (oddTorsionTransport f s kernel_square p odd
          generic_action closed_action transport x) =
      torsionMap closed_action p (torsionMap s p x) :=
  Subtype.ext
    (Classical.choose_spec
      (odd_torsion_transport_exists f s kernel_square p odd
        generic_action closed_action transport x)).2

#print axioms odd_torsion_map_injective
#print axioms odd_torsion_transport_exists
#print axioms oddTorsionTransport
#print axioms odd_torsion_transport_generic
#print axioms odd_torsion_transport_specialization

end
end BealCM.FiveFibre.LocalizedTorsion
