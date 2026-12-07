import GhostBoardLimit
import GhostBoardObservable
import GhostMixedLimit

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace WastlundGhostBoardMatchingLimit

open WastlundGhostBoardSections WastlundGhostBoardLimit WastlundGhostBoardObservable
open WastlundGhostBoardMoments WastlundExponentialBoard WastlundGhostVolume
open WastlundGhostDisintegration WastlundGhostStatistic WastlundGhostDeletion
open WastlundGhostStatisticLimit WastlundGhostMixed WastlundGhostMixedLimit

private def guard {ι : Type*} (D : ℝ) (x : ι → ℝ) (y : ℂ) : ℂ := by
  classical
  exact if ∀ c, 0 ≤ x c then D⁻¹ • y else 0

private theorem guardRecorded {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (D : ℝ) (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ) (z : ℂ) (d : ℕ) :
    guard D x (recorded F w x z d) = readValue F w z d D x := by
  classical
  by_cases hx : ∀ c, 0 ≤ x c <;> simp only [guard,readValue,hx,if_true,if_false]

private theorem guardMixed {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (D : ℝ) (F G : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ) (z : ℂ) (d : ℕ) :
    guard D x (mixed F G w x z d) = readMixed F G w z d D x := by
  classical
  by_cases hx : ∀ c, 0 ≤ x c <;> simp only [guard,readMixed,hx,if_true,if_false]

private theorem removeGuards {ι : Type*} [Fintype ι] [DecidableEq ι] {B h : ℝ}
    (hB : 0 ≤ B) (hh : 0 < h) (D : ℝ) (d : ℕ) (Y : (ι → ℝ) → ℂ)
    (V : (S : Finset ι) → (S → ℝ) → ℂ) (K : ℝ)
    (hp : ‖(h^d)⁻¹ • (∫ x, guard D x (Y x) ∂law ι h) -
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard d, ∫ v in cube (↥S) B,
        guard D (fill S B v) (V S v)‖ ≤ K) :
    ‖(h^d)⁻¹ • (∫ x, D⁻¹ • Y x ∂law ι h) -
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard d, ∫ v in cube (↥S) B, D⁻¹ • V S v‖ ≤ K := by
  have hi : (∫ x, D⁻¹ • Y x ∂law ι h) = ∫ x, guard D x (Y x) ∂law ι h := by
    apply integral_congr_ae
    filter_upwards [WastlundGhostClassifier.ae_nonneg (ι := ι) hh] with x hx
    simp [guard,hx]
  have hv (S : Finset ι) : (∫ v in cube (↥S) B, D⁻¹ • V S v) =
      ∫ v in cube (↥S) B, guard D (fill S B v) (V S v) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hx
    simp [guard,fill_nonnegative hB S hx]
  simp only [hi,hv]
  exact hp

variable {m n : ℕ}
abbrev Family (m n : ℕ) := Set (Finset (Edge (Fin m) (Fin n)))

abbrev ordinaryCompetitor (F : Family m n) (q : ℝ) : Prop :=
  ∀ᵐ a ∂boardLaw m n, ∃ s ∈ F, enabled (∅ : Set (Fin n)) s ∧
    amount a (fun _ => 0) s ≤ q * boardTotal a

abbrev recordedData (F : Family m n) (z : ℂ) (d : ℕ) :
    Board m n × (Fin n → ℝ) → ℂ := fun p => recorded F p.1 p.2 z d

abbrev recordedCubes (F : Family m n) (z : ℂ) (d : ℕ) : Strata m n (Fin n) :=
  fun S p => recorded (F ∩ {s | enabled (S : Set (Fin n)) s})
    p.1 (fill S (boardTotal p.1) p.2) z d

abbrev mixedData (small large : Family m n) (z : ℂ) (d : ℕ) :
    Board m n × (Fin n → ℝ) → ℂ := fun p => mixed small large p.1 p.2 z d

abbrev mixedCubes (small large : Family m n) (z : ℂ) (d : ℕ) : Strata m n (Fin n) :=
  fun S p => mixed (small ∩ {s | enabled (S : Set (Fin n)) s})
    (large ∩ {s | enabled (S : Set (Fin n)) s}) p.1 (fill S (boardTotal p.1) p.2) z d

theorem recordedBoardLimit (F : Family m n) (z : ℂ) (d : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (ht : max z.re 0 * q < 1) (hcomp : ordinaryCompetitor F q) :
    Tendsto (fun h => ∫ a, current d (recordedData F z d) h a ∂boardLaw m n) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (recordedCubes F z d) a ∂boardLaw m n)) := by
  classical
  refine averagedLimit d ht (recordedData F z d) ?_ (recordedCubes F z d) ?_ ?_ ?_
  · exact jointRecorded (fun r c => measurableBoardEntry r c)
      (fun c => (measurable_pi_apply c).comp measurable_snd) F z d
  · intro S
    exact jointRecorded (fun r c => measurableBoardEntry r c)
      (jointFill (measurableTotal m n) S) _ z d
  · filter_upwards [ae_nonnegative m n, ae_total_nonnegative m n, hcomp] with a ha hB hs
    obtain ⟨s,hs,hn,hp⟩ := hs
    intro S v hv
    apply dominated _ a _ ha (fill_nonnegative hB S hv) q _ hq hB _ z d
    exact feasibleEvery F a s hs hn (q*boardTotal a) hp (S : Set (Fin n)) _
  · intro h hh
    filter_upwards [ae_nonnegative m n, ae_total_nonnegative m n, hcomp] with a ha hB hs
    obtain ⟨s,hs,hn,hp⟩ := hs
    apply removeGuards hB hh
    simpa only [recordedData,recordedCubes,guardRecorded,errorConstant] using
      (matchingExpansion F a ha s hs hn q (boardTotal a) hq hq₁ hB hp h hh z d)

theorem mixedBoardLimit (small large : Family m n) (z : ℂ) (d : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (ht : max z.re 0 * q < 1)
    (hsmall : ordinaryCompetitor small q) (hlarge : ordinaryCompetitor large q) :
    Tendsto (fun h => ∫ a, current d (mixedData small large z d) h a ∂boardLaw m n) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (mixedCubes small large z d) a ∂boardLaw m n)) := by
  classical
  refine averagedLimit d ht (mixedData small large z d) ?_ (mixedCubes small large z d) ?_ ?_ ?_
  · exact jointMixed (fun r c => measurableBoardEntry r c)
      (fun c => (measurable_pi_apply c).comp measurable_snd) small large z d
  · intro S
    exact jointMixed (fun r c => measurableBoardEntry r c)
      (jointFill (measurableTotal m n) S) _ _ z d
  · filter_upwards [ae_nonnegative m n,ae_total_nonnegative m n,hsmall,hlarge] with a ha hB hs ht'
    obtain ⟨s,hs,hsn,hps⟩ := hs
    obtain ⟨t,ht',htn,hpt⟩ := ht'
    intro S v hv
    exact mixedBound _ _ a _ ha (fill_nonnegative hB S hv) q _ hq hB
      (feasibleEvery small a s hs hsn _ hps (S : Set (Fin n)) _)
      (feasibleEvery large a t ht' htn _ hpt (S : Set (Fin n)) _) z d
  · intro h hh
    filter_upwards [ae_nonnegative m n,ae_total_nonnegative m n,hsmall,hlarge] with a ha hB hs ht'
    obtain ⟨s,hs,hsn,hps⟩ := hs
    obtain ⟨t,ht',htn,hpt⟩ := ht'
    apply removeGuards hB hh
    simpa only [mixedData,mixedCubes,guardMixed,errorConstant] using
      (mixedExpansion small large a ha s t hs ht' hsn htn q (boardTotal a) hq hq₁ hB
        hps hpt h hh z d)

end WastlundGhostBoardMatchingLimit
