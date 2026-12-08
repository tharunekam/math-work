import QuantitativeSmallStepSharedFreiman
import LocalOriginalDictionaryPolynomial
import OriginalShiftedGridDensity

namespace E138Regularity.PhysicalProbeSampling
open Finset MvPolynomial E138Regularity.Higher OMA.AP4Counting
open scoped BigOperators

/-- A single original physical box in arbitrary dimension for a globally
separated bank of vector-valued sixth-Freiman rows. The geometric rank
bound depends on the coordinate domains, and is independent of the
number of summands in the tensor expression. Actual marks retain their
full relative density. -/
theorem genuine_local_tensor_model {I J : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (labels : Finset J) (weight : J→ZMod p)
    (S : Finset (I→ZMod p)) (g : (I→ZMod p)→ZMod p) {d : ℝ}
    (mass : d*(Fintype.card (I→ZMod p):ℝ)≤S.card)
    (A : I→Finset (ZMod p)) (nonempty : ∀ i, (A i).Nonempty)
    (row : I→ZMod p→J→ZMod p)
    (law : ∀ i, IsAddFreimanHom 6 (A i : Set (ZMod p)) Set.univ (row i))
    (actual : ∀ h∈S, ∀ i, h i∈A i)
    (rep : ∀ h∈S, g h=∑ j∈labels,weight j * ∏ i, row i (h i) j)
    (r : I→ℕ) (rank : ∀ i, 1≤r i) (dense : ∀ i, 1≤density (A i)*(4:ℝ)^(r i)) :
    ∃ sets : I→Finset (AddChar (ZMod p) ℂ),
      (∀ i, (sets i).card≤⌈128*(Real.log 2+
        ((4096*(r i)^2*(r i+2)^2:ℕ):ℝ)*Real.log (1/density (A i)))⌉₊) ∧
      ∀ (C H : ℕ) (R ρ : ℝ), 1<H → H<p → C*H^2≤p → 1≤R →
        ((∑ i, (sets i).card:ℕ):ℝ)≤R → 0<ρ → ρ≤1 →
        (∀ i, ρ≤density (A i)/(8*max 1 ((sets i).card:ℝ))) →
        16*R*Real.log (64/ρ)≤Real.log (H:ℝ) →
        ∃ (q L : ℕ) (base : I→ZMod p) (T : Finset (I→Fin L)) (P : MvPolynomial I (ZMod p)),
          0<q ∧ 0<L ∧ (q:ZMod p)≠0 ∧ C*(q*L)≤p ∧
          Real.exp (Real.log (H:ℝ)/(16*R))≤(L:ℝ) ∧
          d*(Fintype.card (I→Fin L):ℝ)≤T.card ∧ (∀ i, P.degreeOf i≤1) ∧
          ∀ z∈T, let site (i : I) := base i+(z i).val • (q:ZMod p)
            site∈S ∧ MvPolynomial.eval (fun i => ((z i).val:ZMod p)) P=g site := by
  classical
  obtain ⟨sets,ranked,step⟩ := quantitative_small_step_shared_freiman A nonempty row law r rank dense
  refine ⟨sets,ranked,?_⟩
  intro C H R ρ hb hp ec rlo rc ρp ρc radius reserve
  obtain ⟨q,L,slope,qp,lp,nz,span,length,coordinate⟩ :=
    step C H R ρ hb hp ec rlo rc ρp ρc radius reserve
  let shift (z : I→Fin L) (i : I) := (z i).val • (q:ZMod p)
  obtain ⟨base,T,keep,member⟩ := original_shifted_grid_density S shift mass
  choose offset affine using (fun i : I => coordinate i (base i))
  let P := localDictionaryPolynomial labels weight offset slope
  refine ⟨q,L,base,T,P,qp,lp,nz,span,length,keep,
    local_dictionary_polynomial_multiaffine labels weight offset slope,?_⟩
  intro z hz
  let site (i : I) := base i+(z i).val • (q:ZMod p)
  have hs : site∈S := member z hz
  refine ⟨hs,?_⟩
  rw [show g site=_ from rep site hs]
  rw [local_dictionary_polynomial_eval]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun a : ZMod p => weight j*a)
  apply Finset.prod_congr rfl
  intro i _
  have original := affine i (z i).val (z i).isLt (actual site hs i)
  have point := congrFun original j
  simpa only [site,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,mul_comm] using point.symm

end E138Regularity.PhysicalProbeSampling
