import PlanarGram
import OMAStatements.S_erdos_132
import EisensteinTriangleFamily
import Mathlib.Data.List.OfFn

namespace Erdos132.EisensteinPlanarFamily

open Finset Erdos132.PlanarGram Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

noncomputable def embed (z : Site) : Plane :=
  !₂[(z.1:ℝ)-(z.2:ℝ)/2, (Real.sqrt 3/2)*(z.2:ℝ)]

theorem embed_norm (x y : Site) : (normSq x y : ℝ) = (dist (embed x) (embed y))^2 := by
  have coords : (dist (embed x) (embed y))^2 =
      ((embed x) 0-(embed y) 0)^2 + ((embed x) 1-(embed y) 1)^2 := sqDist_coords _ _
  rw [coords]
  simp [embed,normSq]
  linear_combination -((x.2:ℝ)-y.2)^2/4 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

theorem embed_injective : Function.Injective embed := by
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

theorem tip_injective : Function.Injective tipOfFin := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

abbrev Index (m : ℕ) := (Fin m → Bool) × Fin 3

def code (m : ℕ) (j : Index m) : Site := encode (List.ofFn j.1) (tipOfFin j.2)

theorem code_injective (m : ℕ) : Function.Injective (code m) := by
  intro x y eq
  obtain ⟨w,t⟩ := encode_unique (List.ofFn x.1) (List.ofFn y.1)
    (tipOfFin x.2) (tipOfFin y.2) (by simp) eq
  exact Prod.ext (List.ofFn_inj.mp w) (tip_injective t)

noncomputable def sites (m : ℕ) : Finset Plane :=
  univ.image (fun i : Index m => embed (code m i))

theorem sites_card (m : ℕ) : (sites m).card=3*2^m := by
  change ((univ : Finset (Index m)).image (embed ∘ code m)).card = 3*2^m
  rw [card_image_of_injective _ (embed_injective.comp (code_injective m))]
  simp [Index,Nat.mul_comm]

def tipIndex : Tip → Fin 3
  | .origin => 0
  | .unit => 1
  | .negativeOmega => 2

theorem tip_roundtrip (t : Tip) : tipOfFin (tipIndex t) = t := by cases t <;> decide

theorem word_model {m : ℕ} (w : List Bool) (hm : w.length=m) (t : Tip) :
    ∃ i : Index m, code m i=encode w t := by
  subst m
  let f : Fin w.length → Bool := fun i => w[i.val]
  refine ⟨(f,tipIndex t),?_⟩
  change encode (List.ofFn f) (tipOfFin (tipIndex t))=encode w t
  rw [tip_roundtrip,show List.ofFn f=w from List.ofFn_getElem]

/-- The triangle indexed by one fixed binary word has exactly three sites. -/
noncomputable def triangle {m : ℕ} (w : Fin m → Bool) : Finset Plane :=
  univ.image (fun a : Fin 3 => embed (code m (w,a)))

theorem triangle_card {m : ℕ} (w : Fin m → Bool) : (triangle w).card=3 := by
  classical
  have inj : Function.Injective (fun a : Fin 3 => embed (code m (w,a))) := by
    intro a b eq
    exact congrArg Prod.snd (code_injective m (embed_injective eq))
  unfold triangle
  rw [card_image_of_injective _ inj]
  decide

theorem triangles_disjoint {m : ℕ} (u v : Fin m → Bool) (uv : u≠v) :
    Disjoint (triangle u) (triangle v) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,eq⟩ := mem_image.mp hy
  exact uv (congrArg Prod.fst (code_injective m (embed_injective eq.symm)))

theorem sites_eq_union_triangles (m : ℕ) :
    sites m=(univ : Finset (Fin m → Bool)).biUnion triangle := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨⟨w,i⟩,_,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨w,mem_univ _,mem_image_of_mem _ (mem_univ i)⟩
  · intro hx
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact mem_image_of_mem _ (mem_univ (w,i))

/-- Every side of every terminal triangle has the same Euclidean length. -/
theorem terminal_distance {m : ℕ} (w : Fin m → Bool) (a b : Fin 3) (ab : a≠b) :
    dist (embed (code m (w,a))) (embed (code m (w,b)))=Real.sqrt ((3 : ℝ)^m) := by
  have st : tipOfFin a≠tipOfFin b := fun h => ab (tip_injective h)
  have norm : normSq (code m (w,a)) (code m (w,b)) = (3 : ℤ)^m := by
    simpa [code] using equilateral (List.ofFn w) (tipOfFin a) (tipOfFin b) st
  have sq : (dist (embed (code m (w,a))) (embed (code m (w,b))))^2=(3 : ℝ)^m := by
    rw [← embed_norm,norm]
    norm_cast
  rw [← sq,Real.sqrt_sq dist_nonneg]

end Erdos132.EisensteinPlanarFamily

#print axioms Erdos132.EisensteinPlanarFamily.sites_card
#print axioms Erdos132.EisensteinPlanarFamily.word_model

#print axioms Erdos132.EisensteinPlanarFamily.terminal_distance
#print axioms Erdos132.EisensteinPlanarFamily.sites_eq_union_triangles
