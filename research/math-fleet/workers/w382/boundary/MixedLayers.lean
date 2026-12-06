import MixedTail

namespace Erdos142Interval90.Boundary.MixedTail
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped FourTermInterval.GroupedMask

/-- Uniform upper bound for one exact population of the final 23 sites. -/
def Layer (n available budget : Nat) : Prop :=
  ∀ v : Nat → Bool, Free v 23 → count v 0 23 = n → Bounded (mask v 0 23) available budget

theorem layer_of_gallery {n available budget : Nat} {targets : List Nat}
    (cover : ∀ v : Nat → Bool, Free v 23 → count v 0 23 = n → mask v 0 23 ∈ targets)
    (checked : checks targets available budget = true) : Layer n available budget := by
  intro v free size
  exact gallery targets checked (cover v free size)

theorem maximum_layer {available budget : Nat}
    (checked : checks Erdos142Interval90.QuarterCatalogue.targets available budget = true) :
    Layer 14 available budget := by
  apply layer_of_gallery (targets := Erdos142Interval90.QuarterCatalogue.targets) _ checked
  intro v free size
  exact Erdos142Interval90.QuarterCatalogue.classified free (by omega)

/-- Join the exact tail populations with an independent bound on the first 22 sites.
    The terminal count is measured on the same selection in all hypotheses. -/
theorem layered_bound {s : Nat → Bool} {cs : List Nat} {threshold lower frontMax : Nat}
    (known : CapsValid cs) (height : bound cs 23 ≤ 14) (free : Free s 90)
    (low : frontMax + lower ≤ threshold) (positive : 14 < threshold)
    (front : Local 22 (allowed (mask s 0 45)) frontMax)
    (layers : ∀ n, lower ≤ n → n ≤ 14 →
        Layer n (allowed (mask s 0 45)) (threshold - n - 1)) :
    count s 0 90 < count s 0 45 + threshold := by
  let u := fun i => s (45+i)
  let v := fun i => u (22+i)
  have rightFree : Free u 45 := free_translate free (by decide : 45+45≤90)
  have lastFree : Free v 23 := free_translate rightFree (by decide : 22+23≤45)
  have firstFree : Free u 22 := by
    intro a d p lim w x y z
    exact rightFree a d p (by omega) w x y z
  have supported (i : Nat) (hi : i < 22) (on : u i = true) :
      (allowed (mask s 0 45)).testBit i = true := allowed_at free hi on
  have before := front u firstFree supported
  have after := bound_sound known rightFree 22 23 (by decide)
  have same : count v 0 23 = count u 22 23 := by simp only [v,count_translate,Nat.add_zero]
  have split : count u 0 45 = count u 0 22 + count u 22 23 := count_append u 0 22 23
  have shifted : count u 0 45 = count s 45 45 := by simp only [u,count_translate,Nat.add_zero]
  have whole : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  by_cases dense : lower ≤ count v 0 23
  · have sharp := layers _ dense (by omega) v lastFree rfl u rightFree rfl supported
    omega
  · omega

theorem through_twelve {s : Nat → Bool} {cs : List Nat} {t : Nat}
    (known : CapsValid cs) (height : bound cs 23 ≤ 14) (free : Free s 90) (positive : 14 < t)
    (front : Local 22 (allowed (mask s 0 45)) (t-12))
    (twelve : Layer 12 (allowed (mask s 0 45)) (t-12-1))
    (thirteen : Layer 13 (allowed (mask s 0 45)) (t-13-1))
    (fourteen : Layer 14 (allowed (mask s 0 45)) (t-14-1)) :
    count s 0 90 < count s 0 45 + t := by
  apply layered_bound (lower := 12) known height free (by omega) positive front
  intro n lo hi
  have cases : n = 12 ∨ n = 13 ∨ n = 14 := by omega
  rcases cases with rfl | rfl | rfl
  · exact twelve
  · exact thirteen
  · exact fourteen

end Erdos142Interval90.Boundary.MixedTail
