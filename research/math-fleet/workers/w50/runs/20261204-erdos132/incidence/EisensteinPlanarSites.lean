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
  unfold sites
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

end Erdos132.EisensteinPlanarFamily

#print axioms Erdos132.EisensteinPlanarFamily.sites_card
#print axioms Erdos132.EisensteinPlanarFamily.word_model
