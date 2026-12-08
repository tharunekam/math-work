import OriginalRectangleToExactCube
import OriginalChartCertificateToPhysicalBox

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- Convert a true marked rectangle produced by the inductive cover
straight into the registered equal-sided certificate, with the same
physical step and coefficient list. The only density cost is 2^n. -/
theorem registered_chart_of_actual_rectangle {p n K B J : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (ξ : (Fin n → ZMod p) → ZMod p)
    (base : Fin n → ZMod p) (q : ZMod p) (nz : q ≠ 0) (kp : 0 < K) (width : B ≤ K)
    (large : (n+1)*(2*K) ≤ p) (small : 8*((n+1)*(2*K))*q.val ≤ p)
    (len : Fin n → ℕ) (lo : ∀ i, K ≤ len i) (hi : ∀ i, len i ≤ 2*K)
    (marked : Finset ((i : Fin n) → Fin (len i))) {d : ℝ} (nonneg : 0 ≤ d)
    (density : d*(Fintype.card ((i : Fin n) → Fin (len i)) : ℝ) ≤ marked.card)
    (jp : 0 < J) (c : Fin J → Finset (Fin n) → ZMod p)
    (original : ∀ x ∈ marked, (fun i => base i+q*((x i).val : ZMod p)) ∈ A)
    (modeled : ∀ x ∈ marked, ∃ a, physicalFrequency (c a)
      (fun i => base i+q*((x i).val : ZMod p)) = ξ (fun i => base i+q*((x i).val : ZMod p))) :
    ∃ C : OriginalChartCertificate p n B A ξ (d/(2:ℝ)^n),
      C.cellCount=1 ∧ C.alternatives=J := by
  classical
  obtain ⟨s, kept, inside, trueMarks, count⟩ :=
    OMA.OriginalChartCover.exact_cube_from_comparable_rectangle K len lo hi marked
  let lift (j : Fin n → Fin K) (i : Fin n) : Fin (len i) :=
    ⟨s i+(j i).val, (Nat.add_lt_add_left (j i).isLt _).trans_le (inside i)⟩
  have actual (j : Fin n → Fin K) (hj : j ∈ kept) : lift j ∈ marked :=
    trueMarks j hj (lift j) (fun _ => rfl)
  have inj : Function.Injective lift := by
    intro u v same
    funext i
    apply Fin.ext
    have eq : s i+(u i).val=s i+(v i).val := congrArg Fin.val (congrFun same i)
    omega
  have volume : (Fintype.card (Fin n → Fin K) : ℝ) ≤
      (Fintype.card ((i : Fin n) → Fin (len i)) : ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective lift inj
  have realCount : (marked.card : ℝ) ≤ (2:ℝ)^n*(kept.card : ℝ) := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using count :
      marked.card ≤ 2^n*kept.card)
  have total := (mul_le_mul_of_nonneg_left volume nonneg).trans (density.trans realCount)
  have density' : d/(2:ℝ)^n*(Fintype.card (Fin n → Fin K) : ℝ) ≤ (kept.card : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm (kept.card : ℝ)] using total)
  let newBase (i : Fin n) := base i+q*(s i : ZMod p)
  have physical (j : Fin n → Fin K) :
      (fun i => newBase i+q*((j i).val : ZMod p)) =
      (fun i => base i+q*(((lift j i).val) : ZMod p)) := by
    funext i
    simp only [newBase, lift, Nat.cast_add]
    ring
  refine ⟨{
    cellCount := 1
    cellsPositive := by decide
    alternatives := J
    alternativesPositive := jp
    length := fun _ => K
    lengthPositive := fun _ => kp
    retainedWidth := fun _ => width
    base := fun _ => newBase
    step := fun _ => q
    stepNonzero := fun _ => nz
    fits := fun _ => large
    drift := fun _ => small
    coefficient := fun _ => c
    marked := fun _ => kept
    original := fun _ j hj => (physical j).symm ▸ original (lift j) (actual j hj)
    agreement := by
      intro _ j hj
      dsimp only
      rw [physical j]
      exact modeled (lift j) (actual j hj)
    density := by simpa only [Fin.sum_univ_one] using density'
  }, rfl, rfl⟩

end E138Regularity.Higher
