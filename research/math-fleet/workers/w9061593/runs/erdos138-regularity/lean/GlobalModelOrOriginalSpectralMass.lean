import NonaffineOriginalAxisIncidence
import PositiveLocalModelFromTrueRowAffinity

open scoped BigOperators
open Finset Classical OMA.AP4Counting
namespace E138Regularity.PhysicalProbeSampling

/-- In any dimension and with unrestricted genuine row domains, either the
actual output has a positive common scalar multiaffine model or the original
membership spectra have a quantitative nontrivial eighth moment. -/
theorem global_model_or_original_spectral_mass {n p : ℕ} [Fact p.Prime] (hn : 0<n) (hp : 5≤p)
    (S : Finset (Fin n → Fin p)) (g : (Fin n → Fin p) → ZMod p) {d : ℝ} (hd : 0<d)
    (mass : d*(Fintype.card (Fin n → Fin p):ℝ)≤S.card)
    (room : originalAnchorThreshold (d/2) n≤p)
    (law : ∀ i (u : Fin n → Fin p), u∈S →
      IsAddFreimanHom 6 (physicalPrimeRow S u i : Set (ZMod p)) Set.univ
        (fun z => g (Function.update u i ((ZMod.finEquiv p).symm z)))) :
    (∃ (P : MvPolynomial (Fin n) (ZMod p)) (T : Finset (Fin n → Fin p)), T⊆S ∧
      (∀ i, P.degreeOf i≤1) ∧ trueAnchorDensity (d/2) n*(Fintype.card (Fin n → Fin p):ℝ)≤T.card ∧
      ∀ w∈T, MvPolynomial.eval (fun i => ZMod.finEquiv p (w i)) P=g w) ∨
    (d/(2*(n:ℝ)))^8 ≤ 3*(𝔼 i : Fin n, 𝔼 u : Fin n → Fin p,
      nontrivialRowEighth (physicalPrimeRow S u i)) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let M : ℝ := Fintype.card (Fin n → Fin p)
  let B := nonaffineAxisSites S g
  let removed := (univ : Finset (Fin n)).biUnion B
  let V := S \ removed
  have sub : V⊆S := Finset.sdiff_subset
  have positive : 0<M := by
    change 0<(Fintype.card (Fin n → Fin p):ℝ)
    exact_mod_cast Fintype.card_pos
  by_cases keep : (d/2)*M≤V.card
  · left
    have rows (i : Fin n) (u : Fin n → Fin p) (hu : u∈V) :
        ∃ a b : ZMod p, ∀ v : Fin p, Function.update u i v∈V →
          g (Function.update u i v)=a+ZMod.finEquiv p v*b := by
      have good : genuineRowIsScalar S g u i := by
        by_contra notGood
        exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr
          ⟨i,mem_univ _,Finset.mem_filter.mpr ⟨sub hu,notGood⟩⟩)
      obtain ⟨a,b,aff⟩ := good
      refine ⟨b,a,?_⟩
      intro v hv
      rw [aff _ (sub hv)]
      ring
    obtain ⟨P,T,inside,degree,size,agrees⟩ := positive_local_model_of_row_affinity V g
      (ZMod.finEquiv p) (ZMod.finEquiv p).injective rows (by linarith : 0<d/2)
      keep (Fact.out : p.Prime).pos room
    exact ⟨P,T,inside.trans sub,degree,size,agrees⟩
  · right
    have included : removed⊆S := by
      intro u hu
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_filter.mp hi).1
    have parts : (V.card:ℝ)+(removed.card:ℝ)=(S.card:ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card included
    have unionBound : (removed.card:ℝ) ≤ ∑ i : Fin n, ((B i).card:ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : (univ.biUnion B).card≤∑ i : Fin n,(B i).card)
    change d*M ≤ (S.card:ℝ) at mass
    let X (i : Fin n) (u : Fin n → Fin p) := nonaffineRowMass S g u i
    have total : d/2≤∑ i : Fin n, 𝔼 u : Fin n → Fin p, X i u := by
      calc
        d/2 ≤ (∑ i : Fin n, ((B i).card:ℝ))/M := by
          apply (le_div_iff₀ positive).mpr
          linarith only [mass,lt_of_not_ge keep,parts,unionBound]
        _ = ∑ i : Fin n, ((B i).card:ℝ)/M := Finset.sum_div ..
        _ = _ := Finset.sum_congr rfl (fun i _ => nonaffine_axis_fraction S g i)
    have np : 0<(n:ℝ) := by exact_mod_cast hn
    have avg : d/(2*(n:ℝ)) ≤ 𝔼 i : Fin n, 𝔼 u : Fin n → Fin p, X i u := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      apply (le_div_iff₀ np).mpr
      calc
        _ = d/2 := by field_simp [ne_of_gt np] <;> ring
        _ ≤ _ := total
    calc
      _ ≤ (𝔼 i : Fin n, 𝔼 u : Fin n → Fin p, X i u)^8 :=
        pow_le_pow_left₀ (by positivity) avg 8
      _ ≤ 𝔼 i : Fin n, (𝔼 u : Fin n → Fin p, X i u)^8 :=
        even_power_expect_le (fun i => 𝔼 u : Fin n → Fin p, X i u) 4
      _ ≤ 𝔼 i : Fin n, 𝔼 u : Fin n → Fin p, (X i u)^8 :=
        Finset.expect_le_expect (fun i _ => even_power_expect_le (X i) 4)
      _ ≤ 𝔼 i : Fin n, 𝔼 u : Fin n → Fin p, 3*nontrivialRowEighth (physicalPrimeRow S u i) :=
        Finset.expect_le_expect (fun i _ => Finset.expect_le_expect
          (fun u _ => nonaffine_mass_charged_to_row_spectrum hp S g law u i))
      _ = _ := by simp only [← Finset.mul_expect]

end E138Regularity.PhysicalProbeSampling
