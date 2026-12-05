import FormalConjectures.ErdosProblems.«161»

/-! The two vertex colour classes bound the singleton threshold within a factor of two. -/

namespace Erdos161One

open Filter Asymptotics Finset

private def Valid (n : ℕ) (α : ℝ) (m : ℕ) : Prop :=
  ∃ col : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
    ∀ b : Bool, let count := ((X.powersetCard 1).filter (fun e => col e = b)).card
                0 < count ∧ α * (X.card.choose 1 : ℝ) ≤ count

private theorem valid_succ (n : ℕ) (α : ℝ) : Valid n α (n + 1) := by
  refine ⟨fun _ => false, fun X h => ?_⟩
  have hX : X.card ≤ n := by simpa using X.card_le_univ
  omega

theorem threshold_le_succ (n : ℕ) (α : ℝ) :
    Hypergraph.balancedColoringThreshold n 1 α ≤ n + 1 := by
  apply Nat.sInf_le
  exact valid_succ n α

/-- Neither monochromatic class reaches the least balanced threshold. -/
theorem twice_threshold_ge (n : ℕ) (α : ℝ) :
    n + 2 ≤ 2 * Hypergraph.balancedColoringThreshold n 1 α := by
  classical
  let T := Hypergraph.balancedColoringThreshold n 1 α
  have witness : Valid n α T := Nat.sInf_mem
    (show ({m : ℕ | Valid n α m} : Set ℕ).Nonempty from ⟨n + 1, valid_succ n α⟩)
  obtain ⟨col, hcol⟩ := witness
  let V (b : Bool) := (univ : Finset (Fin n)).filter (fun x => col {x} = b)
  have small (b : Bool) : (V b).card < T := by
    by_contra! h
    obtain ⟨e, he⟩ := Finset.card_pos.mp (hcol (V b) h (!b)).1
    obtain ⟨hedge, hopposite⟩ := Finset.mem_filter.mp he
    obtain ⟨hsub, hone⟩ := Finset.mem_powersetCard.mp hedge
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hone
    have hx : x ∈ V b := hsub (Finset.mem_singleton_self x)
    have hsame : col {x} = b := (Finset.mem_filter.mp hx).2
    rw [hsame] at hopposite
    cases b <;> contradiction
  have cover : V false ∪ V true = univ := by
    ext x
    cases h : col {x} <;> simp [V, h]
  have mass := Finset.card_union_le (V false) (V true)
  rw [cover, Finset.card_univ, Fintype.card_fin] at mass
  have hfalse := small false
  have htrue := small true
  change n + 2 ≤ 2 * T
  omega

private theorem dominates (α β : ℝ) :
    (fun n : ℕ => (Hypergraph.balancedColoringThreshold n 1 α : ℝ)) =O[atTop]
      (fun n : ℕ => (Hypergraph.balancedColoringThreshold n 1 β : ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨2, Filter.Eventually.of_forall (fun n => ?_)⟩
  simp only [Real.norm_natCast]
  have h₁ := threshold_le_succ n α
  have h₂ := twice_threshold_ge n β
  have h : Hypergraph.balancedColoringThreshold n 1 α ≤
      2 * Hypergraph.balancedColoringThreshold n 1 β := by omega
  exact_mod_cast h

theorem same_order (α β : ℝ) :
    (fun n : ℕ => (Hypergraph.balancedColoringThreshold n 1 α : ℝ)) =Θ[atTop]
      (fun n : ℕ => (Hypergraph.balancedColoringThreshold n 1 β : ℝ)) :=
  ⟨dominates α β, dominates β α⟩

end Erdos161One

#print axioms Erdos161One.same_order
