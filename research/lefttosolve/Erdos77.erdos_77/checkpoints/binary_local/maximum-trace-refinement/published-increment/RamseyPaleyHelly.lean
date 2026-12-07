prelude
import RamseyPaleyListQuotient

namespace Erdos77PaleyHelly

open Erdos77PaleyBase Erdos77PaleyCompression Erdos77PaleyQuotient

instance decSmall (j a : Fin 7) : Decidable (small j a.val) := by unfold small; infer_instance

private theorem vertex_row : ∀ a : Fin 7, ∃ j : Fin 7, small j a.val := by decide +kernel
private theorem common_edge : ∀ a b : Fin 7, a ≠ b → smallHit a.val b.val = true →
    ∃ j : Fin 7, ∀ c : Fin 7, smallHit a.val c.val = true → smallHit b.val c.val = true →
      small j c.val := by decide +kernel
private theorem within_edge : ∀ j a b : Fin 7, small j a.val → small j b.val →
    smallHit a.val b.val = true := by decide +kernel

/-- Pairwise compatible reduced labels have a common actual-transversal witness row. -/
theorem small_helly {α : Type} (x : α → Fin 7) :
    (∃ j : Fin 7, ∀ a, small j (x a).val) ↔
    (∀ a b, smallHit (x a).val (x b).val = true) := by
  classical
  constructor
  · rintro ⟨j,h⟩ a b
    exact within_edge _ _ _ (h a) (h b)
  · intro h
    by_cases two : ∃ a b, x a ≠ x b
    · obtain ⟨a,b,hab⟩ := two
      obtain ⟨j,hj⟩ := common_edge (x a) (x b) hab (h a b)
      exact ⟨j,fun c => hj (x c) (h a c) (h b c)⟩
    · by_cases has : Nonempty α
      · obtain ⟨a⟩ := has
        obtain ⟨j,hj⟩ := vertex_row (x a)
        refine ⟨j,fun b => ?_⟩
        have eq : x a = x b := Classical.byContradiction (fun hn => two ⟨a,b,hn⟩)
        simpa only [←eq] using hj
      · exact ⟨0,fun b => False.elim (has ⟨b⟩)⟩

/-- For arbitrary list size, the forbidden configuration in the compressed alphabet
is a clique of K+1 message indices in the coordinatewise strong power. -/
theorem cap_iff_clique_free {s n K : Nat} (W : Fin n → Fin s → Fin 7) :
    Cap small (fun a i => (W a i).val) K ↔
      ∀ f : Fin (K+1) → Fin n, (∀ a b, f a=f b → a=b) →
        ¬ (∀ i a b, smallHit (W (f a) i).val (W (f b) i).val = true) := by
  classical
  constructor
  · intro h f inj clique
    have rows (i : Fin s) := (small_helly (fun a => W (f a) i)).mpr (clique i)
    exact h (fun i => Classical.choose (rows i)) f inj
      (fun a i => Classical.choose_spec (rows i) a)
  · intro h I f inj box
    exact h f inj (fun i => (small_helly (fun a => W (f a) i)).mp ⟨I i,fun a => box a i⟩)

/-- Feasible message counts in the original twelve-letter system are exactly the
feasible counts for clique avoidance on the pentagon plus two isolates. -/
theorem actual_feasible_iff_clique_free (s n K : Nat) :
    (∃ W : Fin n → Fin s → Fin 17, (∀ a i, (W a i).val ∈ outside) ∧
      Cap old (fun a i => (W a i).val) K) ↔
    (∃ U : Fin n → Fin s → Fin 7, ∀ f : Fin (K+1) → Fin n,
      (∀ a b, f a=f b → a=b) → ¬(∀ i a b,
      smallHit (U (f a) i).val (U (f b) i).val = true)) := by
  rw [weighted_feasible_iff]
  exact exists_congr (fun U => cap_iff_clique_free U)

/-- The three labelled outsiders 12,13,14 are pairwise compatible, while no
actual row contains all three. This witnesses the need to use the quotient. -/
theorem original_nonhelly : hit 12 13 = true ∧ hit 12 14 = true ∧ hit 13 14 = true ∧
    ∀ p : Fin 10, ¬ (old p 12 ∧ old p 13 ∧ old p 14) := by
  unfold old hit
  rw [exact_actual_rows]
  decide +kernel

end Erdos77PaleyHelly

#print axioms Erdos77PaleyHelly.small_helly
#print axioms Erdos77PaleyHelly.cap_iff_clique_free
#print axioms Erdos77PaleyHelly.actual_feasible_iff_clique_free
#print axioms Erdos77PaleyHelly.original_nonhelly
