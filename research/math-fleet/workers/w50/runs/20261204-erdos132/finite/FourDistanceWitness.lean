import NineTenModels
import NineTenReduction
import Mathlib.Tactic.Positivity

namespace Erdos132.FourDistanceWitness

open Finset Erdos132.PlanarGram
open Erdos132.TriangularModels (Point distSq)
open scoped Classical

private def axial (i : Fin 9) : Point := NineTenModels.leftNine[i.val]'i.isLt
private def lengthCode : Fin 4 → ℤ := ![1,3,4,7]

private theorem listed : ∀ i j : Fin 9, i ≠ j → ∃ k : Fin 4,
    distSq (axial i) (axial j) = lengthCode k := by decide

private theorem occurs : ∀ k : Fin 4, ∃ i j : Fin 9, i ≠ j ∧
    distSq (axial i) (axial j) = lengthCode k := by decide

private theorem code_pos : ∀ k, 0 < lengthCode k := by decide
private theorem code_injective : Function.Injective lengthCode := by
  have injects : ∀ a b : Fin 4, lengthCode a = lengthCode b → a = b := by decide
  exact fun {a b} => injects a b

/-- The scale factor two avoids coordinate division in the 60-degree lattice. -/
noncomputable def location (p : Point) : Plane :=
  WithLp.toLp 2 ![2*(p.1 : ℝ)+(p.2 : ℝ), Real.sqrt 3*(p.2 : ℝ)]

theorem distance_square (p q : Point) :
    sqDist (location p) (location q) = 4 * ((distSq p q : ℤ) : ℝ) := by
  rw [sqDist_coords]
  change (2*(p.1 : ℝ)+(p.2 : ℝ) - (2*(q.1 : ℝ)+(q.2 : ℝ)))^2 +
    (Real.sqrt 3*(p.2 : ℝ) - Real.sqrt 3*(q.2 : ℝ))^2 = _
  rw [show (Real.sqrt 3*(p.2 : ℝ) - Real.sqrt 3*(q.2 : ℝ))^2 =
    (Real.sqrt 3)^2 * ((p.2 : ℝ) - (q.2 : ℝ))^2 by ring,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  simp only [distSq,TriangularModels.normSq, Int.cast_add, Int.cast_mul, Int.cast_sub]
  ring

private noncomputable def vertex (i : Fin 9) : Plane := location (axial i)
private noncomputable def radius (k : Fin 4) : ℝ := Real.sqrt (4*(lengthCode k : ℝ))

private theorem radius_pos (k : Fin 4) : 0 < radius k := by
  have h : (0:ℝ) < (lengthCode k : ℝ) := by exact_mod_cast code_pos k
  exact Real.sqrt_pos.mpr (by positivity)

private theorem radius_injective : Function.Injective radius := by
  intro k l eq
  have hk : (0:ℝ) < (lengthCode k : ℝ) := by exact_mod_cast code_pos k
  have hl : (0:ℝ) < (lengthCode l : ℝ) := by exact_mod_cast code_pos l
  have eq' := congrArg (fun z : ℝ => z^2) eq
  change (Real.sqrt (4*(lengthCode k : ℝ)))^2 = (Real.sqrt (4*(lengthCode l : ℝ)))^2 at eq'
  rw [Real.sq_sqrt (show 0 ≤ 4*(lengthCode k : ℝ) by positivity),
    Real.sq_sqrt (show 0 ≤ 4*(lengthCode l : ℝ) by positivity)] at eq'
  apply code_injective
  exact_mod_cast (show (lengthCode k : ℝ) = (lengthCode l : ℝ) by linarith)

private theorem distance_code {i j : Fin 9} {k : Fin 4}
    (h : distSq (axial i) (axial j) = lengthCode k) : dist (vertex i) (vertex j) = radius k := by
  have sq := distance_square (axial i) (axial j)
  rw [h] at sq
  calc
    _ = Real.sqrt (dist (vertex i) (vertex j)^2) := (Real.sqrt_sq dist_nonneg).symm
    _ = radius k := congrArg Real.sqrt sq

private theorem vertex_injective : Function.Injective vertex := by
  intro i j eq
  by_contra h
  obtain ⟨k, hk⟩ := listed i j h
  have same := distance_code hk
  rw [eq,dist_self] at same
  exact (ne_of_gt (radius_pos k)) same.symm

noncomputable def exampleSites : Finset Plane := univ.image vertex

theorem example_card : exampleSites.card = 9 := by
  classical
  simpa [exampleSites] using (card_image_of_injective univ vertex_injective)

theorem example_spectrum : NineTenReduction.spectrum exampleSites = univ.image radius := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨⟨x,y⟩,edge,rfl⟩ := mem_image.mp hd
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp edge
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk⟩ := listed i j (fun eq => ne (congrArg vertex eq))
    exact mem_image.mpr ⟨k,mem_univ _,(distance_code hk).symm⟩
  · intro hd
    obtain ⟨k,_,rfl⟩ := mem_image.mp hd
    obtain ⟨i,j,ne,code⟩ := occurs k
    have mem (t : Fin 9) : vertex t ∈ exampleSites := mem_image.mpr ⟨t,mem_univ _,rfl⟩
    exact mem_image.mpr ⟨(vertex i,vertex j),mem_offDiag.mpr
      ⟨mem i,mem j,fun eq => ne (vertex_injective eq)⟩,distance_code code⟩

theorem spectrum_card : (NineTenReduction.spectrum exampleSites).card = 4 := by
  classical
  rw [example_spectrum,card_image_of_injective _ radius_injective]
  simp

/-- Seeing ten points is sufficient to certify the global maximum. -/
theorem sharp_of_ten (ten : ∀ A : Finset Plane, A.card = 10 → 5 ≤ (NineTenReduction.spectrum A).card) :
    IsGreatest {n : ℕ | ∃ A : Finset Plane, A.card = n ∧ (NineTenReduction.spectrum A).card ≤ 4} 9 := by
  refine ⟨⟨exampleSites,example_card,spectrum_card.le⟩,?_⟩
  intro n hn
  obtain ⟨A,rfl,small⟩ := hn
  by_contra! large
  obtain ⟨B,sub,sz⟩ := Finset.exists_subset_card_eq (s := A) (by omega : 10 ≤ A.card)
  have le := Finset.card_le_card (NineTenReduction.spectrum_mono sub)
  have lower := ten B sz
  omega

end Erdos132.FourDistanceWitness

#print axioms Erdos132.FourDistanceWitness.distance_square
#print axioms Erdos132.FourDistanceWitness.example_card
#print axioms Erdos132.FourDistanceWitness.spectrum_card
#print axioms Erdos132.FourDistanceWitness.sharp_of_ten
