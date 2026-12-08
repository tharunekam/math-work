import PackedOriginalWindows
import OriginalChartCertificateToPhysicalBox

namespace E138Regularity.Higher
open Finset OMA.PhysicalPolarization
open scoped BigOperators

/-- Some translated copy of any fixed finite list of shifts retains the
full ambient density of the actual marked set, counting original marks. -/
theorem original_translate_retains_density {G J : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] (A : Finset G) (offset : J → G)
    {d : ℝ} (mass : d*(Fintype.card G : ℝ) ≤ A.card) :
    ∃ a : G, d*(Fintype.card J : ℝ) ≤
      ((univ.filter (fun j : J => a+offset j ∈ A)).card : ℝ) := by
  classical
  let score (x : G) : ℝ := if x ∈ A then 1 else 0
  obtain ⟨a, best⟩ := some_grid_retains_total_score (univ : Finset J)
    (fun j => Equiv.addRight (offset j)) score
  have total : (∑ x : G, score x) = (A.card : ℝ) := by
    simp [score, ← Finset.sum_filter]
  have local : (∑ j : J, score ((Equiv.addRight (offset j)) a)) =
      ((univ.filter (fun j : J => a+offset j ∈ A)).card : ℝ) := by
    simp [score, ← Finset.sum_filter]
  rw [card_univ, total, local] at best
  have pos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  refine ⟨a, (le_of_mul_le_mul_left ?_ pos)⟩
  calc
    (Fintype.card G : ℝ)*(d*(Fintype.card J : ℝ)) =
        (Fintype.card J : ℝ)*(d*(Fintype.card G : ℝ)) := by ring
    _ ≤ (Fintype.card J : ℝ)*(A.card : ℝ) := mul_le_mul_of_nonneg_left mass (by positivity)
    _ ≤ _ := best

/-- A family of local models on every translated window yields the
registered geometric certificate with its exact original mark density.
Only one window and the original list length are required. -/
theorem certificate_from_all_translates {p n L B J : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (ξ : (Fin n → ZMod p) → ZMod p) {d : ℝ}
    (mass : d*(Fintype.card (Fin n → ZMod p) : ℝ) ≤ A.card)
    (lp : 0 < L) (width : B ≤ L) (jp : 0 < J) (q : ZMod p) (nz : q ≠ 0)
    (fit : (n+1)*(2*L) ≤ p) (small : 8*((n+1)*(2*L))*q.val ≤ p)
    (models : ∀ a : Fin n → ZMod p, ∃ c : Fin J → Finset (Fin n) → ZMod p,
      ∀ j : Fin n → Fin L,
        (fun i => a i+q*((j i).val : ZMod p)) ∈ A →
        ∃ t, physicalFrequency (c t) (fun i => a i+q*((j i).val : ZMod p)) =
          ξ (fun i => a i+q*((j i).val : ZMod p))) :
    ∃ C : OriginalChartCertificate p n B A ξ d, C.cellCount = 1 ∧ C.alternatives = J := by
  classical
  let offset (j : Fin n → Fin L) (i : Fin n) := q*((j i).val : ZMod p)
  obtain ⟨a, keep⟩ := original_translate_retains_density A offset mass
  obtain ⟨c, agree⟩ := models a
  let marked := univ.filter (fun j : Fin n → Fin L => a+offset j ∈ A)
  refine ⟨{
    cellCount := 1
    cellsPositive := by decide
    alternatives := J
    alternativesPositive := jp
    length := fun _ => L
    lengthPositive := fun _ => lp
    retainedWidth := fun _ => width
    base := fun _ => a
    step := fun _ => q
    stepNonzero := fun _ => nz
    fits := fun _ => fit
    drift := fun _ => small
    coefficient := fun _ => c
    marked := fun _ => marked
    original := fun _ j hj => (mem_filter.mp hj).2
    agreement := fun _ j hj => agree j (mem_filter.mp hj).2
    density := by simpa only [Fin.sum_univ_one] using keep
  }, rfl, rfl⟩

/-- A common ordinary-index affine law on sparse translates is one
actual polynomial in the physical variable. The physical slope is
divided by the same nonzero step that locates the marks. -/
theorem one_axis_physical_polynomial {p : ℕ} [Fact p.Prime] (q a b slope : ZMod p)
    (nz : q ≠ 0) :
    ∃ c : Finset (Fin 1) → ZMod p, ∀ j : ℕ,
      physicalFrequency c (fun _ => a+q*(j : ZMod p)) = b+j • slope := by
  classical
  let linear := slope/q
  let c (S : Finset (Fin 1)) := (if S = ∅ then b-linear*a else 0) +
    (if S = {0} then linear else 0)
  refine ⟨c, ?_⟩
  intro j
  simp only [physicalFrequency, c, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.prod_empty, Finset.prod_singleton, mul_one, nsmul_eq_mul]
  dsimp only [linear]
  field_simp [nz] <;> ring

end E138Regularity.Higher
