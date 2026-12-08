import SharedDomainFreimanContextVectors
import QuantitativeSmallStepSharedFreiman
import OriginalShiftedGridDensity
import PositiveBoxModelFromOriginalContexts

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical MvPolynomial E138Regularity.Higher OMA.AP4Counting
open scoped BigOperators

/-- In all dimensions a separately sixth-Freiman map on a product of
sparse original prime supports admits a polynomial model on a genuine
common-step positive-power box. An arbitrary dense set of genuine marks
inside the product may be specified before the box is chosen. -/
theorem all_order_cartesian_original_local_model {p n : ℕ} [Fact p.Prime]
    (A : Fin n→Finset (ZMod p)) (nonempty : ∀ i, (A i).Nonempty)
    (S : Finset (Fin n→ZMod p)) (g : (Fin n→ZMod p)→ZMod p)
    (inside : ∀ h∈S, ∀ i, h i∈A i) {d : ℝ} (dp : 0<d)
    (mass : d*(Fintype.card (Fin n→ZMod p):ℝ)≤S.card)
    (law : ∀ i (u : Fin n→ZMod p), (∀ j, u j∈A j) →
      IsAddFreimanHom 6 (A i : Set (ZMod p)) Set.univ (fun z => g (Function.update u i z)))
    (r : Fin n→ℕ) (rank : ∀ i, 1≤r i) (dense : ∀ i, 1≤density (A i)*(4:ℝ)^(r i)) :
    ∃ sets : Fin n→Finset (AddChar (ZMod p) ℂ),
      (∀ i, (sets i).card≤⌈128*(Real.log 2+
        ((4096*(r i)^2*(r i+2)^2:ℕ):ℝ)*Real.log (1/density (A i)))⌉₊) ∧
      ∀ (C H : ℕ) (R ρ : ℝ), 0<C → 1<H → H<p → C*H^2≤p → 1≤R →
        ((∑ i, (sets i).card:ℕ):ℝ)≤R → 0<ρ → ρ≤1 →
        (∀ i, ρ≤density (A i)/(8*max 1 ((sets i).card:ℝ))) →
        16*R*Real.log (64/ρ)≤Real.log (H:ℝ) →
        (originalAnchorThreshold d n:ℝ)≤Real.exp (Real.log (H:ℝ)/(16*R)) →
        ∃ (q L : ℕ) (base : Fin n→ZMod p) (T : Finset (Fin n→Fin L))
          (P : MvPolynomial (Fin n) (ZMod p)),
          0<q ∧ 0<L ∧ (q:ZMod p)≠0 ∧ C*(q*L)≤p ∧
          Real.exp (Real.log (H:ℝ)/(16*R))≤(L:ℝ) ∧
          trueAnchorDensity d n*(Fintype.card (Fin n→Fin L):ℝ)≤T.card ∧
          (∀ i, P.degreeOf i≤1) ∧
          ∀ z∈T, let site (i : Fin n) := base i+(z i).val • (q:ZMod p)
            site∈S ∧ MvPolynomial.eval (fun i => ((z i).val:ZMod p)) P=g site := by
  classical
  let X := ∀ j, A j
  let row (i : Fin n) (x : ZMod p) (u : X) := g (Function.update (fun j => (u j).val) i x)
  have rows (i : Fin n) : IsAddFreimanHom 6 (A i : Set (ZMod p)) Set.univ (row i) :=
    true_cartesian_context_row_law (fun j => (A j : Set (ZMod p))) g law i
  obtain ⟨sets,ranked,step⟩ := quantitative_small_step_shared_freiman A nonempty row rows r rank dense
  refine ⟨sets,ranked,?_⟩
  intro C H R ρ cp hb hp ec rlo rc ρp ρc radius reserve anchors
  obtain ⟨q,L,slope,qp,lp,nz,span,length,coordinate⟩ :=
    step C H R ρ hb hp ec rlo rc ρp ρc radius reserve
  let shift (z : Fin n→Fin L) (i : Fin n) := (z i).val • (q:ZMod p)
  obtain ⟨base,V,keep,member⟩ := original_shifted_grid_density S shift mass
  let cell (i : Fin n) (z : Fin L) := base i+z.val • (q:ZMod p)
  choose offset affine using (fun i : Fin n => coordinate i (base i))
  have fit : L≤p := by
    calc
      _ ≤ q*L := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right L qp
      _ ≤ C*(q*L) := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (q*L) cp
      _ ≤ p := span
  have inj : Function.Injective (fun z : Fin L => (z.val:ZMod p)) := by
    intro a b h
    apply Fin.ext
    have e := congrArg ZMod.val h
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (a.isLt.trans_le fit),
      Nat.mod_eq_of_lt (b.isLt.trans_le fit)] using e
  have threshold : originalAnchorThreshold d n≤L := by exact_mod_cast anchors.trans length
  obtain ⟨P,T,sub,degree,total,agreement⟩ :=
    positive_model_from_original_context_vectors A cell g V
      (fun z hz i => inside _ (member z hz) i) offset slope _ inj (by
        intro i z belongs u
        have h := congrFun (affine i z.val z.isLt belongs) u
        simpa only [cell,row,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul] using h) dp keep lp threshold
  exact ⟨q,L,base,T,P,qp,lp,nz,span,length,total,degree,
    fun z hz => ⟨member z (sub hz),agreement z hz⟩⟩

end E138Regularity.PhysicalProbeSampling
