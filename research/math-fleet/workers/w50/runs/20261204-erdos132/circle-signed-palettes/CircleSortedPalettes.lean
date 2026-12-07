import CircleFourSignBudget
import Mathlib.Data.Finset.Sort

namespace Erdos132.CircleSignedGrid
open Finset
open scoped Classical

noncomputable def palette (C R : ℝ) (U : Finset ℝ) :=
  U.image (fun t => C-R*Real.cos t)
noncomputable def upperHalf (U : Finset ℝ) := U.filter (fun t => t∈Set.Icc (0:ℝ) Real.pi)

private theorem signed_witness (C R : ℝ) (U : Finset ℝ) {d : ℝ}
    (hd : d∈palette C R (upperHalf U)) :
    ∃z : ℝ,z∈U ∧ z∈Set.Icc (0:ℝ) Real.pi ∧ C-R*Real.cos z=d := by
  obtain ⟨z,hz,eq⟩ := mem_image.mp hd
  exact ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2,eq⟩

/-- Each length common to two sorted half-circle palettes supplies a
pair of strictly increasing principal angles. Existence, distinctness
and the cosine equation are all derived from the finite spectra. -/
theorem common_grid (C R E S : ℝ) (rp : 0<R) (sp : 0<S) (different : C≠E ∨ R≠S)
    (U V : Finset ℝ) (D : ℕ) (du : (chordCosines U).card≤D) (dv : (chordCosines V).card≤D)
    (inU : ∀u∈U,0≤u ∧ u≤2*Real.pi) (inV : ∀v∈V,0≤v ∧ v≤2*Real.pi) :
    ((palette C R (upperHalf U) ∩ palette E S (upperHalf V)).card-1)^3*(U.card*V.card)≤
      100*(4*D+1)^4 := by
  classical
  let L := palette C R (upperHalf U) ∩ palette E S (upperHalf V)
  change (L.card-1)^3*(U.card*V.card)≤100*(4*D+1)^4
  by_cases nonempty : L.Nonempty
  · let g := L.card-1
    have cardPos : 0<L.card := card_pos.mpr nonempty
    have valid (i : ℕ) (hi : i≤g) : i<L.card := by dsimp [g] at hi; omega
    let index := L.orderIsoOfFin rfl
    let value (i : ℕ) := if h : i<L.card then (index ⟨i,h⟩ : ℝ) else 0
    have picked (i : ℕ) (hi : i≤g) : value i∈L := by
      dsimp only [value]
      rw [dif_pos (valid i hi)]
      exact (index _).property
    have order {i j : ℕ} (hi : i≤g) (hj : j≤g) (lt : i<j) : value i<value j := by
      dsimp only [value]
      rw [dif_pos (valid i hi),dif_pos (valid j hj)]
      exact index.strictMono (show (⟨i,valid i hi⟩ : Fin L.card)<⟨j,valid j hj⟩ from lt)
    let x (i : ℕ) := if h : i≤g then (signed_witness C R U (mem_inter.mp (picked i h)).1).choose else 0
    let y (i : ℕ) := if h : i≤g then (signed_witness E S V (mem_inter.mp (picked i h)).2).choose else 0
    have xspec (i : ℕ) (hi : i≤g) :
        x i∈U ∧ x i∈Set.Icc (0:ℝ) Real.pi ∧ C-R*Real.cos (x i)=value i := by
      dsimp only [x]
      rw [dif_pos hi]
      exact (signed_witness C R U (mem_inter.mp (picked i hi)).1).choose_spec
    have yspec (i : ℕ) (hi : i≤g) :
        y i∈V ∧ y i∈Set.Icc (0:ℝ) Real.pi ∧ E-S*Real.cos (y i)=value i := by
      dsimp only [y]
      rw [dif_pos hi]
      exact (signed_witness E S V (mem_inter.mp (picked i hi)).2).choose_spec
    have grow (F T : ℝ) (tp : 0<T) (z : ℕ→ℝ)
        (data : ∀i≤g,z i∈Set.Icc (0:ℝ) Real.pi ∧ F-T*Real.cos (z i)=value i) :
        StrictMonoOn z (Set.Iic g) := by
      intro i hi j hj ij
      by_contra! reverse
      have re := Real.antitoneOn_cos (data j hj).1 (data i hi).1 reverse
      have multiply := mul_le_mul_of_nonneg_left re tp.le
      have inc := order hi hj ij
      linarith only [multiply,(data i hi).2,(data j hj).2,inc]
    have nondegenerate : (E-C)/S≠0 ∨ R/S≠1 := by
      rcases different with constants|amplitudes
      · exact Or.inl (div_ne_zero (sub_ne_zero.mpr constants.symm) sp.ne')
      · right
        intro eq
        have h := (div_eq_iff sp.ne').mp eq
        exact amplitudes (by linarith)
    have law (i : ℕ) (hi : i≤g) :
        Real.cos (y i)=(E-C)/S+(R/S)*Real.cos (x i) := by
      field_simp [sp.ne']
      linarith only [(xspec i hi).2.2,(yspec i hi).2.2]
    exact signed_cosine_grid ((E-C)/S) (R/S) (div_pos rp sp) nondegenerate U V D du dv inU inV
      g x y (fun i hi => (xspec i hi).2.1) (fun i hi => (yspec i hi).2.1)
      (grow C R rp x (fun i hi => (xspec i hi).2)) (grow E S sp y (fun i hi => (yspec i hi).2))
      law (fun i hi => (xspec i hi).1) (fun i hi => (yspec i hi).1)
  · rw [not_nonempty_iff_eq_empty.mp nonempty]
    simp

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.common_grid
