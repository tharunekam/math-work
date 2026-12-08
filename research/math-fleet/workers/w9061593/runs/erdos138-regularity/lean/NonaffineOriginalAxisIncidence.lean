import OriginalNonaffineRowSpectralPeak
import GenuinePrimeModelOnOneSixthRows

open scoped BigOperators
open Finset Classical OMA.AP4Counting
namespace E138Regularity.PhysicalProbeSampling

/-- Every originally occupied value in this coordinate row, with its actual
surrounding coordinates held fixed, agrees with one affine formula. -/
def genuineRowIsScalar {n p : ℕ} [Fact p.Prime] (S : Finset (Fin n → Fin p))
    (g : (Fin n → Fin p) → ZMod p) (u : Fin n → Fin p) (i : Fin n) : Prop :=
  ∃ a b : ZMod p, ∀ v : Fin p, Function.update u i v∈S →
    g (Function.update u i v)=a*(ZMod.finEquiv p v)+b

noncomputable def nonaffineRowMass {n p : ℕ} [Fact p.Prime] (S : Finset (Fin n → Fin p))
    (g : (Fin n → Fin p) → ZMod p) (u : Fin n → Fin p) (i : Fin n) : ℝ := by
  classical exact if genuineRowIsScalar S g u i then 0 else density (physicalPrimeRow S u i)

noncomputable def nonaffineAxisSites {n p : ℕ} [Fact p.Prime] (S : Finset (Fin n → Fin p))
    (g : (Fin n → Fin p) → ZMod p) (i : Fin n) : Finset (Fin n → Fin p) := by
  classical exact S.filter (fun u => ¬genuineRowIsScalar S g u i)

/-- Counting marked points lying on bad fibers is exactly averaging the
original conditional row densities of those fibers over all contexts. -/
theorem nonaffine_axis_fraction {n p : ℕ} [Fact p.Prime] (S : Finset (Fin n → Fin p))
    (g : (Fin n → Fin p) → ZMod p) (i : Fin n) :
    ((nonaffineAxisSites S g i).card : ℝ)/(Fintype.card (Fin n → Fin p):ℝ)
      = 𝔼 u, nonaffineRowMass S g u i := by
  classical
  let B := nonaffineAxisSites S g i
  let w (u : Fin n → Fin p) : ℝ := if u∈B then 1 else 0
  have total : (B.card:ℝ)/(Fintype.card (Fin n → Fin p):ℝ)=𝔼 u,w u := by
    simp [w, Fintype.expect_eq_sum_div_card]
  rw [total, expect_resample_coordinate i]
  apply Finset.expect_congr rfl
  intro u _
  have same (v : Fin p) :
      genuineRowIsScalar S g (Function.update u i v) i ↔ genuineRowIsScalar S g u i := by
    simp only [genuineRowIsScalar, Function.update_idem]
  by_cases good : genuineRowIsScalar S g u i
  · simp [nonaffineRowMass,good,w,B,nonaffineAxisSites,same]
  · simp only [nonaffineRowMass,if_neg good]
    unfold density
    apply Fintype.expect_equiv (ZMod.finEquiv p).toEquiv
    intro v
    simp [w,B,nonaffineAxisSites,same,good,OMA.AP4Counting.indicator,physicalPrimeRow]

/-- The eighth power of each bad-row incidence density is charged to the
actual spectrum on that row. Freiman laws need only be given at marked sites. -/
theorem nonaffine_mass_charged_to_row_spectrum {n p : ℕ} [Fact p.Prime] (hp : 5≤p)
    (S : Finset (Fin n → Fin p)) (g : (Fin n → Fin p) → ZMod p)
    (law : ∀ i (u : Fin n → Fin p), u∈S →
      IsAddFreimanHom 6 (physicalPrimeRow S u i : Set (ZMod p)) Set.univ
        (fun z => g (Function.update u i ((ZMod.finEquiv p).symm z))))
    (u : Fin n → Fin p) (i : Fin n) :
    (nonaffineRowMass S g u i)^8 ≤ 3*nontrivialRowEighth (physicalPrimeRow S u i) := by
  classical
  let R := physicalPrimeRow S u i
  by_cases good : genuineRowIsScalar S g u i
  · have tail : 0≤nontrivialRowEighth R := Finset.sum_nonneg (fun _ _ => by positivity)
    simp only [nonaffineRowMass, if_pos good, zero_pow (by decide : 8≠0)]
    exact mul_nonneg (by norm_num) tail
  · have rowBad : ¬∃ a b : ZMod p, ∀ z∈R, g (Function.update u i ((ZMod.finEquiv p).symm z))=a*z+b := by
      rintro ⟨a,b,aff⟩
      apply good
      refine ⟨a,b,?_⟩
      intro v hv
      have mem : ZMod.finEquiv p v∈R := by
        simpa [R,physicalPrimeRow] using hv
      simpa using aff _ mem
    have present : R.Nonempty := by
      by_contra empty
      have e : R=∅ := Finset.not_nonempty_iff_eq_empty.mp empty
      exact rowBad ⟨0,0,by simp [e]⟩
    obtain ⟨z,hz⟩ := present
    let v := (ZMod.finEquiv p).symm z
    have hu : Function.update u i v∈S := (Finset.mem_filter.mp hz).2
    have actual : IsAddFreimanHom 6 (R : Set (ZMod p)) Set.univ
        (fun t => g (Function.update u i ((ZMod.finEquiv p).symm t))) := by
      simpa only [R,physicalPrimeRow,Function.update_idem] using law i (Function.update u i v) hu
    simpa only [nonaffineRowMass,if_neg good,R] using
      nonaffine_original_row_eighth hp R ⟨z,hz⟩ _ actual rowBad

end E138Regularity.PhysicalProbeSampling
