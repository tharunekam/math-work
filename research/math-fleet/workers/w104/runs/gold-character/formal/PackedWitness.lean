import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.PackedArithmetic

namespace MathFleet.W104.PackedWitness
open MathFleet.W23.A401119 OMA.S_oeis_a401119

/-- Check the derivative on the supplied inputs and certify every pairwise separation
using a multiplicative inverse of the difference in the packed representation. -/
def rowCheck (n red bits d b : ℕ) (points : List ℕ) (inverse : ℕ → ℕ) : Bool :=
  (points.all fun x =>
    (packedPow n red (x ^^^ 1) bits d ^^^ packedPow n red x bits d) == b) &&
  (points.all fun x => points.all fun y =>
    (x == y) || (packedMul n red (x ^^^ y) (inverse (x ^^^ y)) == 1))

/-- A certificate in a polynomial-basis representation gives a lower bound for the
actual canonical sequence's differential uniformity, without a discrete-log table. -/
theorem canonical_lower_bound (n red bits d b : ℕ) (points : List ℕ) (inverse : ℕ → ℕ)
    (hn : 2 ≤ n) (hd : d < 2^bits)
    (model : packedPow n red 2 (n+1) (2^n) = 2)
    (checked : rowCheck n red bits d b points inverse = true) :
    points.toFinset.card ≤ diffUnif n d := by
  classical
  obtain ⟨z,hz⟩ := packed_model_exists_root_of_frob hn model
  have hn0 : 0<n := by omega
  have htwo : (1 : GaloisField 2 n) + 1 = 0 := CharTwo.add_self_eq_zero _
  let f := packedValue z n
  simp only [rowCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at checked
  obtain ⟨values,separate⟩ := checked
  have value (x : ℕ) (hx : x ∈ points) :
      (f x+1)^d+(f x)^d=f b := by
    have h := congrArg (packedValue z n) (values x hx)
    rw [packed_value_xor z htwo, packed_pow_sound z htwo hn0 _ _ _ _ hz hd,
        packed_pow_sound z htwo hn0 _ _ _ _ hz hd, packed_value_xor z htwo,
        packed_value_one z hn0] at h
    exact h
  have hinj : Set.InjOn f (points.toFinset : Set ℕ) := by
    intro x hx y hy eqv
    by_contra ne
    have hs := separate x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
    have hprod : packedMul n red (x ^^^ y) (inverse (x ^^^ y)) = 1 := by
      simpa [ne] using hs
    have h := congrArg (packedValue z n) hprod
    have he : packedValue z n x = packedValue z n y := eqv
    rw [packed_mul_sound z htwo _ _ _ _ hz, packed_value_xor z htwo, he,
        CharTwo.add_self_eq_zero, zero_mul, packed_value_one z hn0] at h
    exact zero_ne_one h
  have hsub : (↑(points.toFinset.image f) : Set (GaloisField 2 n)) ⊆ differenceFiber d 1 (f b) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact value x (List.mem_toFinset.mp hx)
  have hcard := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj] at hcard
  exact hcard.trans (ncard_differenceFiber_le_diffUnif n d 1 (f b) one_ne_zero)

#print axioms canonical_lower_bound
end MathFleet.W104.PackedWitness
