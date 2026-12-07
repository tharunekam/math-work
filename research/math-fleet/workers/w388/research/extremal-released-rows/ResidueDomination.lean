prelude
import ExtremalRepacking
import Init.Classical

namespace ExtremalRepacking

/-- A surviving coordinate vector differs from a phase in every released coordinate.
    On a product of finite residue alphabets this is adjacency in the product of cliques. -/
def Avoids (rows : List Nat) (a : Nat → Nat) (n : Nat) : Prop :=
  ∀ p ∈ rows, n % p ≠ a p % p

/-- The actual residual sites form a totally dominating set in residue coordinates.
    Duplicate projected sites may be identified. -/
theorem residual_total {allowed : Nat → Prop} {H : Nat} (ext : ¬ Covers allowed (H+1))
    (old a : Nat → Nat) (rows : List Nat) (usable : ∀ p ∈ rows, allowed p) :
    ∃ n, 1 ≤ n ∧ n ≤ H+1 ∧ ¬ FixedHit allowed old rows n ∧ Avoids rows a n := by
  classical
  apply Classical.byContradiction
  intro none
  apply ext
  let b (p : Nat) := if p ∈ rows then a p else old p
  refine ⟨b, fun n lo hi => ?_⟩
  by_cases fixed : FixedHit allowed old rows n
  · obtain ⟨p,valid,outside,hit⟩ := fixed
    exact ⟨p,valid,by simpa only [b,if_neg outside] using hit⟩
  · have hit : ∃ p ∈ rows, n % p = a p % p := by
      apply Classical.byContradiction
      intro miss
      apply none
      exact ⟨n,lo,hi,fixed,fun p hp eq => miss ⟨p,hp,eq⟩⟩
    obtain ⟨p,mem,matched⟩ := hit
    exact ⟨p,usable p mem,by simpa only [b,if_pos mem] using matched⟩

/-- For each phase covering the residual interior, both exteriors are its graph neighbors. -/
theorem private_phase_has_both_neighbors {allowed : Nat → Prop} {H : Nat}
    (ext : ¬ Covers allowed (H+1)) (old a : Nat → Nat) (rows : List Nat)
    (usable : ∀ p ∈ rows, allowed p)
    (phase : ∀ n, 1 ≤ n → n ≤ H → ¬ FixedHit allowed old rows n →
      ∃ p ∈ rows, n % p = a p % p) : Avoids rows a 0 ∧ Avoids rows a (H+1) := by
  classical
  let b (p : Nat) := if p ∈ rows then a p else old p
  have covers : ∀ n, 1 ≤ n → n ≤ H → ∃ p, allowed p ∧ n % p = b p % p := by
    intro n lo hi
    by_cases h : FixedHit allowed old rows n
    · obtain ⟨p,valid,outside,hit⟩ := h
      exact ⟨p,valid,by simpa only [b,if_neg outside] using hit⟩
    · obtain ⟨p,mem,hit⟩ := phase n lo hi h
      exact ⟨p,usable p mem,by simpa only [b,if_pos mem] using hit⟩
  constructor
  · intro p mem
    simpa only [b,if_pos mem] using left_survives ext b covers p (usable p mem)
  · intro p mem
    simpa only [b,if_pos mem] using right_survives ext b covers p (usable p mem)

end ExtremalRepacking
#print axioms ExtremalRepacking.residual_total
#print axioms ExtremalRepacking.private_phase_has_both_neighbors
