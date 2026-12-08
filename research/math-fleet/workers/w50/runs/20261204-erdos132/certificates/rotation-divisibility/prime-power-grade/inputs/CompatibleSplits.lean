import DyadicRare

namespace Erdos132.CompatibleSplits

open PlanarGram
open OMA.S_erdos_132 (rareDistances)

def «prefix» (bit : ℕ → Plane → Bool) (t : ℕ) (x : Plane) (k : ℕ) : Bool :=
  if k<t then bit k x else false

theorem prefix_eq {bit : ℕ → Plane → Bool} {t : ℕ} {x y : Plane} :
    «prefix» bit t x = «prefix» bit t y ↔ ∀ k<t, bit k x=bit k y := by
  constructor
  · intro h k hk
    simpa [«prefix»,hk] using congrFun h k
  · intro h
    funext k
    by_cases hk : k<t <;> simp [«prefix»,hk,h]

/-- Equal-distance comparisons are needed only on pairs internal to their current blocks.
A separating sequence of compatible splits already proves the canonical logarithmic bound. -/
theorem canonical (A : Finset Plane) (bit : ℕ → Plane → Bool)
    (separate : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ k, bit k x ≠ bit k y)
    (compatible : ∀ x ∈ A, ∀ y ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist x y = dist a b → ∀ k,
      «prefix» bit k x = «prefix» bit k y → «prefix» bit k a = «prefix» bit k b →
      ((bit k x ≠ bit k y) ↔ (bit k a ≠ bit k b))) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  let observed (d : ℝ) (k : ℕ) := ∃ x ∈ A, ∃ y ∈ A, dist x y=d ∧ bit k x ≠ bit k y
  let grade (d : ℝ) := if h : ∃ k, observed d k then Nat.find h else 0
  have before {d : ℝ} (seen : ∃ k, observed d k) {x y : Plane} (xa : x ∈ A) (ya : y ∈ A)
      (eq : dist x y=d) : «prefix» bit (Nat.find seen) x = «prefix» bit (Nat.find seen) y := by
    apply prefix_eq.mpr
    intro k hk
    by_contra diff
    exact (Nat.find_min seen hk) ⟨x,xa,y,ya,eq,diff⟩
  have crossing {d : ℝ} (seen : ∃ k, observed d k) {x y : Plane} (xa : x ∈ A) (ya : y ∈ A)
      (eq : dist x y=d) : bit (Nat.find seen) x ≠ bit (Nat.find seen) y := by
    obtain ⟨a,ha,b,hb,same,diff⟩ := Nat.find_spec seen
    exact (compatible a ha b hb x xa y ya (same.trans eq.symm) (Nat.find seen)
      (before seen ha hb same) (before seen xa ya eq)).mp diff
  apply DyadicRare.card_le_two_pow_rare_of_bipartite_blocks A grade («prefix» bit) bit
  intro x xa y ya ne t
  obtain ⟨k,hk⟩ := separate x xa y ya ne
  have seen : ∃ k, observed (dist x y) k := ⟨k,x,xa,y,ya,rfl,hk⟩
  simp only [grade,dif_pos seen]
  constructor
  · intro eq
    subst t
    exact ⟨before seen xa ya rfl,crossing seen xa ya rfl⟩
  · rintro ⟨pref,diff⟩
    have small := Nat.find_min' seen (show observed (dist x y) t from ⟨x,xa,y,ya,rfl,diff⟩)
    apply le_antisymm small
    by_contra! lt
    exact (crossing seen xa ya rfl) ((prefix_eq.mp pref) _ lt)

#print axioms prefix_eq
#print axioms canonical

end Erdos132.CompatibleSplits
