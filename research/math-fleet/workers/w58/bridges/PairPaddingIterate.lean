import PairPaddingEdges
import PairPaddingVacancies

/-! Repeatedly append a parity-switched matching to obtain arbitrary odd
integer dilations of the cube dimension, preserving each centered degree. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2

namespace MathFleet.W58.PairPaddingIterate

open MathFleet.W58.CanonicalPairPadding
open MathFleet.W58.VacancyPrice (excess vacancy)

def Band (η : ℝ) {n : ℕ} (G : SimpleGraph (Cube n)) : Prop :=
  ∀ v, |2*(G.degree v : ℝ)-(n : ℝ)| ≤ η*(n : ℝ)

private theorem degree_bound {n : ℕ} (G : SimpleGraph (Cube n)) (hG : G ≤ hypercube n)
    (v : Cube n) : |2*(G.degree v : ℤ)-(n : ℤ)| ≤ (n : ℤ) := by
  classical
  have hd : G.degree v ≤ n := by
    rw [degree_eq_card_flip G hG v]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  apply abs_le.mpr
  constructor <;> omega

private theorem iterate {n : ℕ} (hn : 0 < n) (H : SimpleGraph (Cube n))
    (hH : H ≤ hypercube n) (hf : ¬ cycleGraph 4 ⊑ H) (k : ℕ) :
    ∃ M : SimpleGraph (Cube (n+2*k)), M ≤ hypercube (n+2*k) ∧
      (¬ cycleGraph 4 ⊑ M) ∧
      ((n+2*k : ℕ) : ℝ) * excess M = (n : ℝ) * excess H ∧
      ((n+2*k : ℕ) : ℝ)^2 * vacancy M = (n : ℝ)^2 * vacancy H ∧
      ∀ v, |2*(M.degree v : ℤ)-((n+2*k : ℕ) : ℤ)| ≤ (n : ℤ) := by
  induction k with
  | zero =>
    exact ⟨H, hH, hf, rfl, rfl, degree_bound H hH⟩
  | succ k ih =>
    obtain ⟨M, hM, hMf, he, hv, hb⟩ := ih
    let m := n+2*k
    have hm : 0 < m := by dsimp [m]; omega
    have hz : (m : ℝ)+2 ≠ 0 := by positivity
    let F := fun _ : PairPadding.Rail => M
    refine ⟨graph F parity, graph_le F parity (fun _ => hM),
      graph_free F (fun _ => hM) (fun _ => hMf), ?_, ?_, ?_⟩
    · change ((m+2 : ℕ) : ℝ) * excess (graph (fun _ => M) parity) = _
      rw [graph_excess_repeat hm M, Nat.cast_add, Nat.cast_ofNat]
      calc
        _ = (m : ℝ)*excess M := by field_simp [hz] <;> ring
        _ = _ := he
    · change ((m+2 : ℕ) : ℝ)^2 * vacancy (graph (fun _ => M) parity) = _
      rw [PairPaddingVacancies.graph_vacancy_repeat hm M, Nat.cast_add, Nat.cast_ofNat]
      calc
        _ = (m : ℝ)^2*vacancy M := by field_simp [hz] <;> ring
        _ = _ := hv
    · intro v
      change |2*((graph F parity).degree v : ℤ)-((m+2 : ℕ) : ℤ)| ≤ _
      rw [centered_degree]
      exact hb _

/-- Filling all extra axis pairs gives an actual graph in an arbitrary fixed
odd multiple of the original dimension. Both price quantities scale exactly. -/
theorem dilate {n : ℕ} (hn : 0 < n) (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hf : ¬ cycleGraph 4 ⊑ H) (k : ℕ) :
    ∃ M : SimpleGraph (Fin ((2*k+1)*n) → Bool),
      M ≤ hypercube ((2*k+1)*n) ∧ (¬ cycleGraph 4 ⊑ M) ∧
      Band (1/((2*k+1 : ℕ) : ℝ)) M ∧
      excess M = excess H/((2*k+1 : ℕ) : ℝ) ∧
      vacancy M = vacancy H/((2*k+1 : ℕ) : ℝ)^2 := by
  obtain ⟨M,hM,hfM,he,hv,hb⟩ := iterate hn H hH hf (k*n)
  have dim : (2*k+1)*n = n+2*(k*n) := by ring
  have dimr : ((n+2*(k*n) : ℕ) : ℝ) = ((2*k+1 : ℕ) : ℝ)*(n : ℝ) := by
    exact_mod_cast dim.symm
  have hL : ((2*k+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [dim]
  refine ⟨M,hM,hfM,?_,?_,?_⟩
  · intro v
    calc
      _ ≤ (n : ℝ) := by exact_mod_cast hb v
      _ = _ := by rw [dimr]; field_simp [hL]
  · apply (eq_div_iff hL).mpr
    rw [dimr] at he
    have h : (n : ℝ) * (excess M * ((2*k+1 : ℕ) : ℝ) - excess H) = 0 := by
      linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn')
  · apply (eq_div_iff (pow_ne_zero 2 hL)).mpr
    rw [dimr] at hv
    have h : (n : ℝ)^2 * (vacancy M * ((2*k+1 : ℕ) : ℝ)^2 - vacancy H) = 0 := by
      linear_combination hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hn'))

end MathFleet.W58.PairPaddingIterate

#print axioms MathFleet.W58.PairPaddingIterate.dilate
