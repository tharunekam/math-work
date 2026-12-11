import SplitForestAnchors

namespace Erdos1052.SplitForestDyadic

/-- Data needed from the factorization of p+1 in a forest of ordinary primes.
The permutation records every root and every supplied child with multiplicity. -/
structure OrdinaryForest (bin val : Nat → Nat) where
  vertices : List Nat
  roots : List Nat
  children : Nat → List Nat
  supplied : vertices.Perm (roots ++ vertices.flatMap children)
  factor : ∀ p ∈ vertices, p + 1 = 2 ^ bin p * 53 ^ val p * (children p).prod
  positive : ∀ p ∈ vertices, 0 < p
  evenFactor : ∀ p ∈ vertices, 0 < bin p

private theorem binaryFactor {xs : List Nat} {b s : Nat → Nat} {ch : Nat → List Nat}
    (factor : ∀ p ∈ xs, p + 1 = 2 ^ b p * 53 ^ s p * (ch p).prod) :
    2 ^ (xs.map b).sum ∣ eulerNum xs := by
  induction xs with
  | nil => simp [eulerNum]
  | cons p xs ih =>
    have hp := factor p (by simp)
    obtain ⟨m, hm⟩ := ih (fun q h => factor q (by simp [h]))
    refine ⟨53 ^ s p * (ch p).prod * m, ?_⟩
    change (p + 1) * eulerNum xs = _
    rw [hp, hm, List.map_cons, List.sum_cons, Nat.pow_add]
    ac_rfl

private theorem oddProduct {xs : List Nat} (odd : ∀ p ∈ xs, p % 2 = 1) :
    xs.prod % 2 = 1 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.prod_cons, Nat.mul_mod, odd p (by simp), ih (fun q h => odd q (by simp [h]))]

private theorem smallRoot {xs : List Nat} {A : Nat}
    (len : 2 ≤ xs.length) (pos : ∀ p ∈ xs, 0 < p) (bound : xs.prod ≤ A ^ 2) :
    ∃ p ∈ xs, p ≤ A := by
  cases xs with
  | nil => simp at len
  | cons p xs =>
    cases xs with
    | nil => simp at len
    | cons q tail =>
      by_cases hp : p ≤ A
      · exact ⟨p, by simp, hp⟩
      by_cases hq : q ≤ A
      · exact ⟨q, by simp, hq⟩
      have pp := pos p (by simp)
      have pt : 1 ≤ tail.prod := List.prod_pos_iff_forall_pos_nat.mpr (fun x h =>
        pos x (by simp [h]))
      have tooBig : A ^ 2 < (p :: q :: tail).prod := calc
        A ^ 2 = A * A := Nat.pow_two A
        _ ≤ p * A := Nat.mul_le_mul_right _ (by omega)
        _ < p * q := Nat.mul_lt_mul_of_pos_left (by omega) pp
        _ ≤ (p * q) * tail.prod := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p * q) pt
        _ = _ := by simp only [List.prod_cons, Nat.mul_assoc]
      exact False.elim ((Nat.not_lt_of_ge bound) tooBig)

/-- Sharp conditional split-forest bound from the unitary product, both
root products, and the actual per-vertex prime factorizations. The
minimum-root estimate and both anchor inequalities are derived internally. -/
theorem fullForestBound {bin val : Nat → Nat} (U W : OrdinaryForest bin val)
    (outside : List Nat) {k a e : Nat}
    (hk : 10 ≤ k) (ambient : 3 * k ≤ e)
    (half : 2 * U.roots.prod = 53 ^ k + 1)
    (cubic : W.roots.prod = (53 ^ k) ^ 2 - 53 ^ k + 1)
    (split : 2 ≤ W.roots.length)
    (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum (ordinaryVertices U.vertices W.vertices outside) =
      2 * 2 ^ a * 53 ^ e * (ordinaryVertices U.vertices W.vertices outside).prod)
    (odd : ∀ p ∈ ordinaryVertices U.vertices W.vertices outside, p % 2 = 1)
    (aMod : a % 4 = 2) (three : 3 ∣ a) :
    let V := (U.vertices.map val).sum + (W.vertices.map val).sum
    let B := (U.vertices.map bin).sum + (W.vertices.map bin).sum
    V + 250 ≤ 3 * k ∧ e - 3 * k + 250 ≤ e - V ∧ 1431 ≤ B ∧ 1446 ≤ a := by
  let A := 53 ^ k
  have pA : 0 < A := Nat.pow_pos (by decide)
  have A2 : A ≤ A ^ 2 := by
    simpa only [Nat.pow_one] using (Nat.pow_le_pow_right pA (by decide : 1 ≤ 2))
  have inForest : ∀ q ∈ W.roots, q ∈ W.vertices := fun q h =>
    W.supplied.mem_iff.mpr (List.mem_append_left _ h)
  have bound : W.roots.prod ≤ A ^ 2 := by change W.roots.prod = A ^ 2 - A + 1 at cubic; omega
  obtain ⟨p, member, small⟩ := smallRoot split (fun q h => W.positive q (inForest q h)) bound
  have memP := inForest p member
  have supplyU := forestCancellation U.supplied U.factor
  have supplyW := forestCancellation W.supplied W.factor
  rw [cubic] at supplyW
  exact splitValuations (A := 53 ^ k) hk rfl half
    (List.prod_pos_iff_forall_pos_nat.mpr U.positive) (List.prod_pos_iff_forall_pos_nat.mpr W.positive)
    (W.positive p memP) small supplyU supplyW (eulerUpper U.positive U.evenFactor)
    (eulerUpper W.positive W.evenFactor) (eulerLower _) (memberEuler memP)
    (anchorEuler unitary) ambient
    (anchorBinary unitary (oddProduct odd) (binaryFactor U.factor) (binaryFactor W.factor)) (by omega)

end Erdos1052.SplitForestDyadic
