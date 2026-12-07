import RamseyBounds
import RamseyWeightedSubstitution
import Mathlib.Algebra.Order.Floor.Ring

namespace Erdos77Substitution

open Finset SimpleGraph

/-- The maximum order of a two-colouring whose monochromatic clique
orders are all bounded by k, with exact attainment in RamseyBounds. -/
noncomputable def extremalMass (k : ℕ) : ℕ := diagonalRamsey (k+1)-1

private theorem card_of_free {V : Type*} (G : SimpleGraph V) (k : ℕ) (free : G.CliqueFree (k+1))
    (s : Finset V) (clique : G.IsClique (s : Set V)) : s.card≤k := by
  by_contra! big
  have excludes := SimpleGraph.CliqueFree.mono (show k+1≤s.card by omega) free
  exact excludes s ⟨clique,rfl⟩

/-- Substitute independent choices of actual critical graphs. This is a
lower recursion for the canonical Ramsey sequence with variable block
sizes, valid for every weighted finite template. -/
theorem canonical_substitution {I : Type*} [Fintype I]
    (T : SimpleGraph I) (k : I → ℕ) (K : ℕ)
    (cap : ∀ s : Finset I,T.IsClique (s : Set I) ∨ Tᶜ.IsClique (s : Set I) →
      (∑ i∈s,k i)≤K) : (∑ i,extremalMass (k i))≤extremalMass K := by
  classical
  let V (i : I) := Fin (extremalMass (k i))
  have existsBlock (i : I) : ∃ B : SimpleGraph (V i),
      B.CliqueFree (k i+1) ∧ Bᶜ.CliqueFree (k i+1) :=
    Erdos77Bounds.exists_critical_graph (k:=k i+1) (by omega)
  choose B red blue using existsBlock
  let H := substitute T B
  have redCap : H.CliqueFree (K+1) := by
    intro C hit
    have bnd := clique_card_le_weight_cap T B k K
      (fun i => card_of_free (B i) (k i) (red i)) (fun s hs => cap s (Or.inl hs))
      C hit.isClique
    have eq := hit.card_eq
    omega
  have blueCap : Hᶜ.CliqueFree (K+1) := by
    change (substitute T B)ᶜ.CliqueFree (K+1)
    rw [complement_substitute]
    intro C hit
    have bnd := clique_card_le_weight_cap Tᶜ (fun i => (B i)ᶜ) k K
      (fun i => card_of_free (B i)ᶜ (k i) (blue i)) (fun s hs => cap s (Or.inr hs))
      C hit.isClique
    have eq := hit.card_eq
    omega
  have below : Fintype.card (Sigma V)<diagonalRamsey (K+1) := by
    by_contra! above
    exact Erdos77Bounds.diagonalRamsey_property_of_card (K+1) above H ⟨redCap,blueCap⟩
  have card : Fintype.card (Sigma V)=∑ i,extremalMass (k i) := by
    simp [V]
  rw [card] at below
  change (∑ i,extremalMass (k i))≤diagonalRamsey (K+1)-1
  omega

/-- The same recurrence at every integer scale, from nonnegative real
weights and the true red and blue monochromatic clique budget. -/
theorem canonical_floor_substitution {I : Type*} [Fintype I]
    (T : SimpleGraph I) (w : I → ℝ) (nonneg : ∀ i,0≤w i)
    (cap : ∀ s : Finset I,T.IsClique (s : Set I) ∨ Tᶜ.IsClique (s : Set I) →
      (∑ i∈s,w i)≤1) (K : ℕ) :
    (∑ i,extremalMass ⌊(K:ℝ)*w i⌋₊)≤extremalMass K := by
  classical
  apply canonical_substitution T _ K
  intro s hs
  have raw : (∑ i∈s,((⌊(K:ℝ)*w i⌋₊ : ℕ):ℝ))≤(K:ℝ) := calc
    _ ≤ ∑ i∈s,(K:ℝ)*w i := Finset.sum_le_sum
      (fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (nonneg i)))
    _ = (K:ℝ)*(∑ i∈s,w i) := (Finset.mul_sum ..).symm
    _ ≤ (K:ℝ)*1 := mul_le_mul_of_nonneg_left (cap s hs) (Nat.cast_nonneg _)
    _ = _ := mul_one _
  exact_mod_cast raw

end Erdos77Substitution

#print axioms Erdos77Substitution.canonical_substitution
#print axioms Erdos77Substitution.canonical_floor_substitution
