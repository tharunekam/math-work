import SplitForestRootGroups
import SplitForestRootFactors

/-!
# The ordinary prime-root groups of a divisor product

An odd product dividing the special Euler component gives genuinely grouped prime
roots of its factors. The complete supplier permutation removes overlaps, and the
ordinary descendant bounds apply without separate coprimality premises.
-/

namespace Erdos1052.SplitForestDyadic

private theorem productPrimeGroups {xs : List Nat} (nz : xs.prod ≠ 0) :
    xs.prod.primeFactorsList.Perm (xs.map Nat.primeFactorsList).flatten := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≠ 0 := fun h => nz (by simp [h])
    have ht : xs.prod ≠ 0 := fun h => nz (by simp [h])
    exact (Nat.perm_primeFactorsList_mul hx ht).trans ((ih ht).append_left _)

/-- A single product divisibility gives a simultaneous prime-factor partition
with all multiplicities. Only 2 and 53 are omitted in the ambient list. -/
theorem ordinaryDivisorGroups {M : Nat} (xs : List Nat) (Mpos : M ≠ 0)
    (div : xs.prod ∣ M) (no2 : ¬ 2 ∣ xs.prod) (no53 : ¬ 53 ∣ xs.prod) :
    ∃ rest, (ordinaryParts M).Perm ((xs.map Nat.primeFactorsList).flatten ++ rest) := by
  let keep := fun p : Nat => p != 2 && p != 53
  have nz : xs.prod ≠ 0 := fun hz => no2 (hz ▸ dvd_zero _)
  have kept : xs.prod.primeFactorsList.filter keep = xs.prod.primeFactorsList := by
    apply List.filter_eq_self.mpr
    intro p hp
    have d := Nat.dvd_of_mem_primeFactorsList hp
    have h2 : p ≠ 2 := fun eq => no2 (eq ▸ d)
    have h53 : p ≠ 53 := fun eq => no53 (eq ▸ d)
    simp [keep, h2, h53]
  obtain ⟨rest, part⟩ := ((Nat.primeFactorsList_sublist_of_dvd div Mpos).filter keep).exists_perm_append
  rw [kept] at part
  exact ⟨rest, part.trans ((productPrimeGroups nz).append_right rest)⟩

private theorem ordinaryOfDvd {p M : Nat} (Mpos : M ≠ 0) (prime : p.Prime)
    (div : p ∣ M) (two : p ≠ 2) (exc : p ≠ 53) : p ∈ ordinaryParts M := by
  apply List.mem_filter.mpr
  exact ⟨(Nat.mem_primeFactorsList_iff_dvd Mpos prime).mpr div, by
    change (p != 2 && p != 53) = true
    simp [two, exc]⟩

private theorem listProdOdd {S : List Nat} (odd : ∀ p ∈ S, p % 2 = 1) : S.prod % 2 = 1 := by
  induction S with
  | nil => rfl
  | cons p ps ih =>
    rw [List.prod_cons, Nat.mul_mod, odd p (by simp), ih (fun q h => odd q (by simp [h]))]

/-- Actual prime-factor groups for any odd divisor product of 53^e+1.
The binary root condition 65 ∣ 2^a+1 follows in the level-18 anchor residue. -/
theorem divisorGroupBounds {S : List Nat} {a e : Nat} (nd : S.Nodup)
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 53) (odd : ∀ p ∈ S, p % 2 = 1)
    (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum S = 2 * 2 ^ a * 53 ^ e * S.prod)
    (binary : 65 ∣ 2 ^ a + 1) (xs : List Nat) (no2 : ¬ 2 ∣ xs.prod)
    (div : xs.prod ∣ 53 ^ e + 1) :
    let F := primeForest primes odd unitary
    let U := F.sectorVertices nd ((xs.map Nat.primeFactorsList).map groupSelector)
    (∀ x ∈ xs, (F.select nd (groupSelector x.primeFactorsList)).roots.prod = x) ∧
      64 * eulerNum U < 65 * U.prod ∧ (U.map successorBin).sum + 7 ≤ a := by
  let F := primeForest primes odd unitary
  have m : (53 ^ e + 1) % 53 ≠ 0 := by
    cases e with
    | zero => decide
    | succ n => rw [Nat.pow_succ, Nat.add_mod]; simp
  have no53 : ¬ 53 ∣ xs.prod := fun h => m (Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h div))
  obtain ⟨rest, sp⟩ := ordinaryDivisorGroups xs (Nat.succ_ne_zero _) div no2 no53
  have part : F.roots.Perm (ordinaryParts (2 ^ a + 1) ++
      ((xs.map Nat.primeFactorsList).flatten ++ rest)) := sp.append_left _
  have five := ordinaryOfDvd (Nat.succ_ne_zero _) (by decide : Nat.Prime 5)
    (Nat.dvd_trans (by decide : 5 ∣ 65) binary) (by decide) (by decide)
  have thirteen := ordinaryOfDvd (Nat.succ_ne_zero _) (by decide : Nat.Prime 13)
    (Nat.dvd_trans (by decide : 13 ∣ 65) binary) (by decide) (by decide)
  have three : 3 ∈ F.children 5 := ordinaryOfDvd (by decide : 5 + 1 ≠ 0)
    (by decide) (by decide) (by decide) (by decide)
  have seven : 7 ∈ F.children 13 := ordinaryOfDvd (by decide : 13 + 1 ≠ 0)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨capture, cap, bits⟩ :=
    F.groupAnchorBounds nd part five thirteen three seven unitary (listProdOdd odd)
  refine ⟨?_, cap, bits⟩
  intro x hx
  have xp : x ≠ 0 := by
    intro z
    have dx := List.dvd_prod hx
    rw [z, zero_dvd_iff] at dx
    exact no2 (dx ▸ dvd_zero _)
  exact (capture _ (List.mem_map.mpr ⟨x, hx, rfl⟩)).trans (Nat.prod_primeFactorsList xp)

end Erdos1052.SplitForestDyadic
