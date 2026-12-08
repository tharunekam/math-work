import TranslatedSparseHoleTemplateRuns
import SmallPositiveSharedFreimanStep

open Finset Classical OMA.AP4Counting E138Regularity.Higher
open scoped BigOperators
namespace E138Regularity.PhysicalProbeSampling

/-- Quantitative all-dimensional physical scalar agreement from genuinely
approximate translated subrows. The only joint rank cost is paid by the
finite templates, independent of all genuine transverse contexts. -/
theorem positive_model_from_robust_translated_templates {n p : ℕ} [Fact p.Prime]
    {J : Type*} [Fintype J] (S V : Finset (Fin n → ZMod p)) (g : (Fin n → ZMod p) → ZMod p)
    (sub : V⊆S) {d : ℝ} (dp : 0<d) (mass : d*(Fintype.card (Fin n → ZMod p):ℝ)≤V.card)
    (D : J → Finset (ZMod p)) (positive : ∀ j,0<density (D j))
    (law : ∀ i (u : Fin n → ZMod p), u∈S → IsAddFreimanHom 6
      (originalContextDomain S u i : Set (ZMod p)) Set.univ (fun z => g (Function.update u i z)))
    (covers : ∀ u∈V, ∀ i, ∃ (j : J) (s : ZMod p) (A : Finset (ZMod p)),
      A⊆originalContextDomain S u i ∧ A⊆actualTemplateTranslate (D j) s ∧
      4096*(density (actualTemplateTranslate (D j) s \ A))^3≤(density (D j))^4)
    (C H : ℕ) (R : ℝ) (hh : 1<H) (hp : H<p) (drift : C*H^2≤p) (rp : 1≤R)
    (rank : ((∑ j,(physicalTemplateChars (D j)).card : ℕ):ℝ)≤R)
    (reserve : 16*R*Real.log (64/(1/4:ℝ))≤Real.log (H:ℝ))
    (anchor : ((max 2 (originalAnchorThreshold d n):ℕ):ℝ)≤Real.exp (Real.log (H:ℝ)/(16*R))) :
    ∃ (q L : ℕ) (base : Fin n → ZMod p) (T : Finset (Fin n → Fin L))
      (P : MvPolynomial (Fin n) (ZMod p)), 0<q ∧ q≤H ∧ (q:ZMod p)≠0 ∧ C*(q*L)≤p ∧
      Real.exp (Real.log (H:ℝ)/(16*R))≤(L:ℝ) ∧
      trueAnchorDensity d n*(Fintype.card (Fin n → Fin L):ℝ)≤T.card ∧ (∀ i,P.degreeOf i≤1) ∧
      ∀ w∈T, let site (i : Fin n) := base i+(w i).val•(q:ZMod p)
        site∈V ∧ MvPolynomial.eval (fun i => ((w i).val:ZMod p)) P=g site := by
  classical
  let K := (univ : Finset J).biUnion (fun j => physicalTemplateChars (D j))
  have card : (K.card:ℝ)≤R := (by
    exact_mod_cast (Finset.card_biUnion_le : K.card≤∑ j,(physicalTemplateChars (D j)).card) :
      (K.card:ℝ)≤((∑ j,(physicalTemplateChars (D j)).card:ℕ):ℝ)).trans rank
  obtain ⟨m,L,mp,_lp,bins,width,scale,large⟩ := exists_quantitative_bohr_parameters (H:ℝ) R (1/4) K.card
    (by exact_mod_cast hh) rp card (by norm_num) (by norm_num) reserve
  have slots : (m+1)^(2*K.card)≤H := (by exact_mod_cast bins : (m+1)^(2*K.card)<H).le
  obtain ⟨q,qp,qH,qnz,inK⟩ := small_positive_original_bohr_step K mp hp slots
  have LH : L≤H := by exact_mod_cast (by linarith [show (0:ℝ)≤L by positivity] : (L:ℝ)≤H)
  have physical : C*(q*L)≤p := calc
    _ ≤ C*(H*H) := Nat.mul_le_mul_left C (Nat.mul_le_mul qH LH)
    _ = C*H^2 := by ring
    _ ≤ p := drift
  have wide : max 2 (originalAnchorThreshold d n)≤L := by exact_mod_cast anchor.trans large
  have eps : (0:ℝ)≤4/(m:ℝ) := by positivity
  have per (j : J) (k : ℕ) (hk : k<L) (χ : AddChar (ZMod p) ℂ) (hχ : χ∈physicalTemplateChars (D j)) :
      3/4≤(χ (k•(q:ZMod p))).re := by
    have all := shortMultiples_subset_complexBohr K (4/(m:ℝ)) (1/4) eps (q:ZMod p) inK L
      (by nlinarith only [scale,mul_nonneg (by positivity : (0:ℝ)≤L) eps])
    have inRun := all ((mem_shortMultiples (q:ZMod p) L (k•(q:ZMod p))).mpr ⟨k,hk,rfl⟩)
    have within := (mem_filter.mp inRun).2 χ (Finset.mem_biUnion.mpr ⟨j,mem_univ _,hχ⟩)
    have re := (abs_le.mp ((Complex.abs_re_le_norm (χ (k•(q:ZMod p))-1)).trans within)).1
    simp only [Complex.sub_re,Complex.one_re] at re
    linarith
  have run := translated_templates_give_genuine_common_run S V D (q:ZMod p) positive covers per
  obtain ⟨base,T,P,total,degree,agrees⟩ := positive_original_model_of_common_four_difference_run S V g sub dp
    mass (q:ZMod p) ((le_max_left _ _).trans wide) (LH.trans hp.le) ((le_max_right _ _).trans wide) law run
  exact ⟨q,L,base,T,P,qp,qH,qnz,physical,large,total,degree,agrees⟩

end E138Regularity.PhysicalProbeSampling
