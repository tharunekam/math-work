import EisensteinRange
import EisensteinTriangleFamily
import Mathlib.Data.List.OfFn

namespace Erdos132.EisensteinPlanarFamily

open Finset Erdos132.PlanarGram Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

noncomputable def embed (z : Site) : Plane :=
  !₂[(z.1:ℝ)-(z.2:ℝ)/2, (Real.sqrt 3/2)*(z.2:ℝ)]

private theorem embed_norm (x y : Site) : (normSq x y : ℝ) = (dist (embed x) (embed y))^2 := by
  have coords : (dist (embed x) (embed y))^2 =
      ((embed x) 0-(embed y) 0)^2 + ((embed x) 1-(embed y) 1)^2 := sqDist_coords _ _
  rw [coords]
  simp [embed,normSq]
  linear_combination -((x.2:ℝ)-y.2)^2/4 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

private theorem embed_injective : Function.Injective embed := by
  intro x y eq
  have hy := congrArg (fun p : Plane => p 1) eq
  have hx := congrArg (fun p : Plane => p 0) eq
  have hy' : (Real.sqrt 3 / 2)*(x.2:ℝ) = (Real.sqrt 3 / 2)*(y.2:ℝ) := by
    simpa [embed] using hy
  have ys : (x.2:ℝ) = (y.2:ℝ) := mul_left_cancel₀ (by positivity) hy'
  have hx' : (x.1:ℝ)-(x.2:ℝ)/2=(y.1:ℝ)-(y.2:ℝ)/2 := by simpa [embed] using hx
  rw [ys] at hx'
  have xs : (x.1 : ℝ) = y.1 := by linarith only [hx']
  exact Prod.ext (by exact_mod_cast xs) (by exact_mod_cast ys)

def tipOfFin (i : Fin 3) : Tip :=
  if i=0 then .origin else if i=1 then .unit else .negativeOmega

private theorem tip_injective : Function.Injective tipOfFin := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

abbrev Index (m : ℕ) := (Fin m → Bool) × Fin 3

def code (m : ℕ) (j : Index m) : Site := encode (List.ofFn j.1) (tipOfFin j.2)

private theorem code_injective (m : ℕ) : Function.Injective (code m) := by
  intro x y eq
  obtain ⟨w,t⟩ := encode_unique (List.ofFn x.1) (List.ofFn y.1)
    (tipOfFin x.2) (tipOfFin y.2) (by simp) eq
  exact Prod.ext (List.ofFn_inj.mp w) (tip_injective t)

noncomputable def sites (m : ℕ) : Finset Plane :=
  univ.image (fun i : Index m => embed (code m i))

theorem sites_card (m : ℕ) : (sites m).card=3*2^m := by
  unfold sites
  rw [card_image_of_injective _ (embed_injective.comp (code_injective m))]
  simp [Index,Nat.mul_comm]

/-- There are 3·2^m explicit planar sites, partitioned into 2^m equilateral
triangles. They determine at least m globally rare Euclidean distances. -/
theorem many_rare (m : ℕ) : m ≤ (rareDistances (sites m)).card := by
  classical
  let decode := Function.invFun embed
  have left : ∀ z, decode (embed z)=z := Function.leftInverse_invFun embed_injective
  have metric (x : Plane) (hx : x∈sites m) (y : Plane) (hy : y∈sites m) :
      (normSq (decode x) (decode y) : ℝ) = 1*(dist x y)^2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [left,left,one_mul]
    exact embed_norm _ _
  have omits (k : ℕ) (hk : k ∉ ({m}:Finset ℕ)) (x : Plane) (hx : x∈sites m) :
      tritAt k (decode x)≠2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [left]
    apply outside_tip_omits_two
    simpa using hk
  have bound := EisensteinRare.scaled_bound (sites m) decode 1 zero_lt_one metric
    {m} (fun _ _ => 2) (by intros; decide) omits
  apply EisensteinRare.many_rare_at_threshold (n := (sites m).card) (b := 1)
  · simpa using bound
  · rw [sites_card]; simp

end Erdos132.EisensteinPlanarFamily

#print axioms Erdos132.EisensteinPlanarFamily.sites_card
#print axioms Erdos132.EisensteinPlanarFamily.many_rare
