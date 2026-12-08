import SplitForestPrimeFactors
import SplitForestPartition
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.NormNum.Prime

namespace Erdos1052.SplitForestDyadic

theorem successorBin_eq (p : Nat) : successorBin p = (p + 1).factorization 2 :=
  Nat.primeFactorsList_count_eq
theorem successorVal_eq (p : Nat) : successorVal p = (p + 1).factorization 53 :=
  Nat.primeFactorsList_count_eq

private theorem memParts {q n : Nat} (hn : n ≠ 0) :
    q ∈ ordinaryParts n ↔ q.Prime ∧ q ∣ n ∧ q ≠ 2 ∧ q ≠ 53 := by
  change q ∈ n.primeFactorsList.filter (fun a => a != 2 && a != 53) ↔ _
  simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, Nat.mem_primeFactorsList hn]
  grind

private theorem ordinaryFactors {n : Nat} (h2 : ¬ 2 ∣ n) (h53 : ¬ 53 ∣ n) :
    ordinaryParts n = n.primeFactorsList := by
  apply List.filter_eq_self.mpr
  intro p hp
  have d := Nat.dvd_of_mem_primeFactorsList hp
  have h : p ≠ 2 := fun e => h2 (e ▸ d)
  have h' : p ≠ 53 := fun e => h53 (e ▸ d)
  change (p != 2 && p != 53) = true
  simp [h, h']

private theorem successorBit {p : Nat} (odd : p % 2 = 1) : 0 < successorBin p := by
  apply List.count_pos_iff.mpr
  apply (Nat.mem_primeFactorsList_iff_dvd (Nat.succ_ne_zero _) Nat.prime_two).mpr
  exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)

/-- Construct the complete ordinary forest solely by factoring the Euler
components of the unitary product. -/
def primeForest {a e : Nat} {S : List Nat}
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 53) (odd : ∀ p ∈ S, p % 2 = 1)
    (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum S = 2 * 2 ^ a * 53 ^ e * S.prod) :
    OrdinaryForest successorBin successorVal where
  vertices := S
  roots := ordinaryParts (2 ^ a + 1) ++ ordinaryParts (53 ^ e + 1)
  children := fun p => ordinaryParts (p + 1)
  supplied := allSuppliers primes unitary
  factor := fun p _ => successorFactorization p
  positive := fun p h => (primes p h).1.pos
  evenFactor := fun p h => successorBit (odd p h)

private theorem binaryRoots {a : Nat} (aMod : a % 4 = 2) (three : 3 ∣ a) :
    5 ∈ ordinaryParts (2 ^ a + 1) ∧ 13 ∈ ordinaryParts (2 ^ a + 1) := by
  have mod65 : 2 ^ a % 65 = 64 := calc
    _ = 2 ^ (12 * (a / 12) + 6) % 65 :=
      congrArg (fun z : Nat => 2 ^ z % 65) (by omega)
    _ = 64 := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 12),
        show 2 ^ 12 % 65 = 1 by decide, Nat.one_pow]
  have D : 65 ∣ 2 ^ a + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  exact ⟨(memParts (Nat.succ_ne_zero _)).mpr
      ⟨by decide, Nat.dvd_trans (by decide : 5 ∣ 65) D, by decide, by decide⟩,
    (memParts (Nat.succ_ne_zero _)).mpr
      ⟨by decide, Nat.dvd_trans (by decide : 13 ∣ 65) D, by decide, by decide⟩⟩

private theorem capture {L R : List Nat} (nd : R.Nodup) (nl : L.Nodup) (sub : L ⊆ R) :
    (R.filter fun p => decide (p ∈ L)).Perm L := by
  apply (List.perm_ext_iff_of_nodup (nd.filter _) nl).mpr
  intro p
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨sub h, h⟩⟩

private theorem atLeastTwo {n : Nat} (hn : 1 < n) (np : ¬ n.Prime) :
    2 ≤ n.primeFactorsList.length := by
  have prod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
  cases h : n.primeFactorsList with
  | nil => rw [h] at prod; simp at prod; omega
  | cons p ps =>
    cases ps with
    | nil =>
      have prime := Nat.prime_of_mem_primeFactorsList (show p ∈ n.primeFactorsList by simp [h])
      rw [h] at prod
      simp at prod
      exact False.elim (np (prod ▸ prime))
    | cons q qs => simp

set_option maxRecDepth 8192 in
/-- A prime cofactor of the 53-component whose successor is divisible by
1747 would force the supply chain 1747→19→5. The binary component
already supplies 5, violating the unique occurrence of every ordinary prime. -/
theorem compositeFrom1747 {S : List Nat} {a e C : Nat} (nd : S.Nodup)
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 53) (odd : ∀ p ∈ S, p % 2 = 1)
    (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum S = 2 * 2 ^ a * 53 ^ e * S.prod)
    (aMod : a % 4 = 2) (aThree : 3 ∣ a) (dC : C ∣ 53 ^ e + 1)
    (c2 : ¬ 2 ∣ C) (c53 : ¬ 53 ∣ C) (next : 1747 ∣ C + 1) : ¬ C.Prime := by
  let F := primeForest primes odd unitary
  have r5 : 5 ∈ F.roots := List.mem_append_left _ (binaryRoots aMod aThree).1
  have nextVertex : ∀ {q p : Nat}, p ∈ S → q ∈ ordinaryParts (p + 1) → q ∈ S :=
    fun hp hq => F.supplied.mem_iff.mpr (List.mem_append_right _ (List.mem_flatMap_of_mem hp hq))
  intro prime
  have rC : C ∈ F.roots := List.mem_append_right _ ((memParts (Nat.succ_ne_zero _)).mpr
    ⟨prime, dC, fun h => c2 (h ▸ Nat.dvd_refl 2), fun h => c53 (h ▸ Nat.dvd_refl 53)⟩)
  have vC : C ∈ S := F.supplied.mem_iff.mpr (List.mem_append_left _ rC)
  have v1747 : 1747 ∈ S := nextVertex vC ((memParts (Nat.succ_ne_zero _)).mpr
    ⟨by norm_num, next, by decide, by decide⟩)
  have v19 : 19 ∈ S := nextVertex v1747 ((memParts (Nat.succ_ne_zero _)).mpr
    ⟨by decide, by decide, by decide, by decide⟩)
  have edge : 5 ∈ F.children 19 := (memParts (by decide : 19 + 1 ≠ 0)).mpr
    ⟨by decide, by decide, by decide, by decide⟩
  have sep := (List.pairwise_append.mp (F.supplied.nodup nd)).2.2
  exact sep 5 r5 5 (List.mem_flatMap_of_mem v19 edge) rfl

private theorem specialSublist {n M : Nat} (d : n ∣ M) (Mpos : M ≠ 0)
    (h2 : ¬ 2 ∣ n) (h53 : ¬ 53 ∣ n) : n.primeFactorsList.Sublist (ordinaryParts M) := by
  rw [← ordinaryFactors h2 h53]
  exact (Nat.primeFactorsList_sublist_of_dvd d Mpos).filter _

/-- The forest bound for the concrete prime-factor lists of the two special
Euler components and every ordinary successor. Only integer divisibility,
the sizes of the root cofactors, and the original product enter as inputs. -/
theorem primeFactorBound {S : List Nat} {a e k N C : Nat}
    (nd : S.Nodup) (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 53)
    (odd : ∀ p ∈ S, p % 2 = 1)
    (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum S = 2 * 2 ^ a * 53 ^ e * S.prod)
    (hk : 10 ≤ k) (ambient : 3 * k ≤ e) (aMod : a % 4 = 2) (aThree : 3 ∣ a)
    (half : 2 * N = 53 ^ k + 1) (cubic : C = (53 ^ k) ^ 2 - 53 ^ k + 1)
    (dN : N ∣ 53 ^ e + 1) (dC : C ∣ 53 ^ e + 1)
    (n2 : ¬ 2 ∣ N) (n53 : ¬ 53 ∣ N) (c2 : ¬ 2 ∣ C) (c53 : ¬ 53 ∣ C)
    (cop : ∀ q, q ∣ N → q ∣ C → q = 1) (cBig : 1 < C) (split : ¬ C.Prime) :
    let F := primeForest primes odd unitary
    let U := (F.select nd fun p => decide (p ∈ N.primeFactorsList)).vertices
    let W := (F.select nd fun p => decide (p ∈ C.primeFactorsList)).vertices
    let V := (U.map successorVal).sum + (W.map successorVal).sum
    let B := (U.map successorBin).sum + (W.map successorBin).sum
    V + 250 ≤ 3 * k ∧ e - 3 * k + 250 ≤ e - V ∧ 1431 ≤ B ∧ 1446 ≤ a := by
  let F := primeForest primes odd unitary
  let l := fun p => decide (p ∈ N.primeFactorsList)
  let r := fun p => decide (p ∈ C.primeFactorsList)
  have rootsNd := (List.pairwise_append.mp (F.supplied.nodup nd)).1
  change (ordinaryParts (2 ^ a + 1) ++ ordinaryParts (53 ^ e + 1)).Nodup at rootsNd
  have groups := List.pairwise_append.mp rootsNd
  have sN := specialSublist dN (Nat.succ_ne_zero _) n2 n53
  have sC := specialSublist dC (Nat.succ_ne_zero _) c2 c53
  have capN : (F.roots.filter l).Perm N.primeFactorsList :=
    capture rootsNd (sN.nodup groups.2.1) (fun _ h => List.mem_append_right _ (sN.subset h))
  have capC : (F.roots.filter r).Perm C.primeFactorsList :=
    capture rootsNd (sC.nodup groups.2.1) (fun _ h => List.mem_append_right _ (sC.subset h))
  have nonzeroN : N ≠ 0 := fun zero => n2 (zero ▸ dvd_zero _)
  have hn := capN.prod_nat.trans (Nat.prod_primeFactorsList nonzeroN)
  have hc := capC.prod_nat.trans (Nat.prod_primeFactorsList (by omega : C ≠ 0))
  have separate : ∀ q ∈ F.roots, l q = true → r q = true → False := by
    intro q _ hl hr
    have hq := of_decide_eq_true hl
    have prime := Nat.prime_of_mem_primeFactorsList hq
    exact prime.ne_one (cop q (Nat.dvd_of_mem_primeFactorsList hq)
      (Nat.dvd_of_mem_primeFactorsList (of_decide_eq_true hr)))
  obtain ⟨five, thirteen⟩ := binaryRoots aMod aThree
  have untouched {q : Nat} (mem : q ∈ ordinaryParts (2 ^ a + 1)) :
      l q = false ∧ r q = false := by
    have notSpecial : q ∉ ordinaryParts (53 ^ e + 1) := fun h => groups.2.2 q mem q h rfl
    have noN : q ∉ N.primeFactorsList := fun h => notSpecial (sN.subset h)
    have noC : q ∉ C.primeFactorsList := fun h => notSpecial (sC.subset h)
    exact ⟨decide_eq_false noN, decide_eq_false noC⟩
  have edge3 : 3 ∈ F.children 5 := (memParts (by decide : 5 + 1 ≠ 0)).mpr
    ⟨by decide, by decide, by decide, by decide⟩
  have edge7 : 7 ∈ F.children 13 := (memParts (by decide : 13 + 1 ≠ 0)).mpr
    ⟨by decide, by decide, by decide, by decide⟩
  apply completeSupplierBound F nd l r separate hk ambient (by rw [hn,half])
    (by rw [hc,cubic]) (by rw [capC.length_eq]; exact atLeastTwo cBig split)
    unitary odd aMod aThree (List.mem_append_left _ five) (List.mem_append_left _ thirteen)
    edge3 edge7 (untouched five).1 (untouched thirteen).1 (untouched five).2 (untouched thirteen).2

end Erdos1052.SplitForestDyadic
