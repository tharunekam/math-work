import RayEndpointAdapter
import OriginalPolicyCounts

open scoped BigOperators
namespace VegaRayEndpoint
noncomputable section
open VegaC00Sharp (ray boundary uniform cycleSupport)
open VegaRayPolicies.GraphCounts (statistics half units raw point)

def highFull (b : V → Bool) (i : V) : Nat :=
  if b i then (if VegaC00Primitive.capacity0 i.val = 1 then 1 else 0) else 0

def lowFull (b : V → Bool) (i : V) : Nat :=
  if b i then (if VegaC00Primitive.capacity0 i.val = 0 then 1 else 0) else 0

private theorem cap_cases : ∀ i : V, VegaC00Primitive.capacity0 i.val = 0 ∨
    VegaC00Primitive.capacity0 i.val = 1 := by decide +kernel

private theorem original_support : ∀ i : V,
    i ∈ cycleSupport ↔ VegaC00Primitive.capacity0 i.val = 1 := by decide +kernel

theorem ray_scaled (t : ℝ) (i : V) :
    ray t i = (if VegaC00Primitive.capacity0 i.val = 1 then 26 - 16*t else 10*t) / 130 := by
  by_cases h : VegaC00Primitive.capacity0 i.val = 1
  · have hi := (original_support i).mpr h
    simp [ray, boundary, uniform, h, hi] <;> ring
  · have hi : i ∉ cycleSupport := fun hm => h ((original_support i).mp hm)
    simp [ray, boundary, uniform, h, hi] <;> ring

private theorem full_coordinate (t : ℝ) (b : V → Bool) (i : V) :
    (if b i = true then 130 * ray t i else 0) =
      units (26-16*t) (highFull b) i + units (10*t) (lowFull b) i := by
  rcases cap_cases i with hc | hc <;> cases hb : b i <;>
    simp [ray_scaled, highFull, lowFull, units, hc, hb] <;> ring

theorem full_mass_scaled (t : ℝ) (p : V) (b : V → Bool) :
    130 * (∑ i ∈ full b, ray t i) =
      ((statistics (highFull b) (lowFull b) p).inside : ℝ) * (26-16*t) +
      ((statistics (highFull b) (lowFull b) p).outside : ℝ) * (10*t) := by
  calc
    _ = ∑ i ∈ full b, 130 * ray t i := by rw [Finset.mul_sum]
    _ = ∑ i : V, (if b i = true then 130 * ray t i else 0) := by
      simp only [full, Finset.sum_filter]
    _ = ∑ i : V, (units (26-16*t) (highFull b) i + units (10*t) (lowFull b) i) :=
      Finset.sum_congr rfl (fun i _ => full_coordinate t b i)
    _ = _ := VegaRayPolicies.GraphCounts.full_mass (highFull b) (lowFull b) p (26-16*t) (10*t)

theorem residual_scaled (t : ℝ) (p : V) (b : V → Bool) :
    130 * residual t b = 65 - ((statistics (highFull b) (lowFull b) p).inside : ℝ) * (26-16*t)
      - ((statistics (highFull b) (lowFull b) p).outside : ℝ) * (10*t) := by
  unfold residual
  rw [mul_sub, full_mass_scaled t p b]
  ring

/-- In the seven-count convention the two full classes are disjoint, the pivot contributes
only its residual, and all three coordinates are expressed in units of 1/130. -/
theorem selector_as_count_half (t : ℝ) (p : V) (b : V → Bool) (hp : b p = false) :
    selector t p b = half (highFull b) (lowFull b) p (26-16*t) (10*t) (130*residual t b) := by
  funext i
  rw [selector_apply]
  by_cases hi : i = p
  · subst i
    simp [half, raw, units, point, highFull, lowFull, hp] <;> ring
  · rcases cap_cases i with hc | hc <;> cases hb : b i <;>
      simp [hi, hc, hb, half, raw, units, point, highFull, lowFull, ray_scaled] <;> ring

end
end VegaRayEndpoint
#print axioms VegaRayEndpoint.ray_scaled
#print axioms VegaRayEndpoint.residual_scaled
#print axioms VegaRayEndpoint.selector_as_count_half
