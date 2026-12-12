import SplitForestReachability
import Mathlib.Data.Nat.Factors

namespace Erdos1052.SplitForestDyadic

open List

private def ordinary (q : Nat) : Bool := q != 2 && q != 53

/-- Ordinary prime factors, retaining every occurrence. -/
def ordinaryParts (n : Nat) : List Nat := n.primeFactorsList.filter ordinary

/-- The two valuation labels of the successor factor p+1. -/
def successorBin (p : Nat) : Nat := (p + 1).primeFactorsList.count 2
def successorVal (p : Nat) : Nat := (p + 1).primeFactorsList.count 53

private theorem splitProduct (L : List Nat) :
    L.prod = 2 ^ L.count 2 * 53 ^ L.count 53 * (L.filter ordinary).prod := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    by_cases h2 : q = 2
    · subst q
      simp only [List.prod_cons, ih]
      simp [ordinary, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    · by_cases h53 : q = 53
      · subst q
        simp only [List.prod_cons, ih]
        simp [ordinary, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
      · have keep : ordinary q = true := by simp [ordinary, h2, h53]
        rw [List.filter_cons_of_pos keep, List.prod_cons, ih, List.prod_cons]
        simp only [List.count_cons_of_ne h2, List.count_cons_of_ne h53]
        ac_rfl

theorem successorFactorization (p : Nat) :
    p + 1 = 2 ^ successorBin p * 53 ^ successorVal p * (ordinaryParts (p + 1)).prod :=
  (Nat.prod_primeFactorsList (Nat.succ_ne_zero p)).symm.trans (splitProduct _)

private theorem partsMul {m n : Nat} (hm : m ≠ 0) (hn : n ≠ 0) :
    (ordinaryParts (m * n)).Perm (ordinaryParts m ++ ordinaryParts n) := by
  simpa only [ordinaryParts, List.filter_append] using
    (Nat.perm_primeFactorsList_mul hm hn).filter ordinary

private theorem partsList {xs : List Nat} (pos : ∀ p ∈ xs, 0 < p) :
    (ordinaryParts xs.prod).Perm (xs.flatMap ordinaryParts) := by
  induction xs with
  | nil => simp [ordinaryParts]
  | cons p ps ih =>
    have hp := pos p (by simp)
    have ht : ∀ q ∈ ps, 0 < q := fun q hq => pos q (by simp [hq])
    have hpos := List.prod_pos_iff_forall_pos_nat.mpr ht
    exact (partsMul hp.ne' hpos.ne').trans ((ih ht).append_left _)

private theorem partsOfOrdinaries {S : List Nat}
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 53) : (ordinaryParts S.prod).Perm S := by
  have perm := Nat.primeFactorsList_unique (n := S.prod) rfl (fun p hp => (primes p hp).1)
  have filt : S.filter ordinary = S := List.filter_eq_self.mpr (by
    intro p hp
    obtain ⟨_, h2, h53⟩ := primes p hp
    simp [ordinary, h2, h53])
  simpa only [ordinaryParts, filt] using perm.symm.filter ordinary

private theorem partsPow {p : Nat} (prime : p.Prime) (ex : p = 2 ∨ p = 53) (k : Nat) :
    ordinaryParts (p ^ k) = [] := by
  rw [ordinaryParts, prime.primeFactorsList_pow]
  apply List.filter_eq_nil_iff.mpr
  intro q hq
  obtain rfl := List.eq_of_mem_replicate hq
  rcases ex with rfl | rfl <;> decide

/-- Equality of the unitary products forces an exact partition of the
ordinary primes. The two special components supply the external roots;
all other suppliers are the ordinary primes appearing in S. -/
theorem allSuppliers {a e : Nat} {S : List Nat}
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 53)
    (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum S = 2 * 2 ^ a * 53 ^ e * S.prod) :
    S.Perm ((ordinaryParts (2 ^ a + 1) ++ ordinaryParts (53 ^ e + 1)) ++
      S.flatMap (fun p => ordinaryParts (p + 1))) := by
  have Spos := List.prod_pos_iff_forall_pos_nat.mpr (fun p hp => (primes p hp).1.pos)
  have posN : ∀ p ∈ S.map Nat.succ, 0 < p := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.zero_lt_succ q
  have numPos : 0 < eulerNum S := List.prod_pos_iff_forall_pos_nat.mpr posN
  have one : ordinaryParts 2 = [] := by simp [ordinaryParts, ordinary, Nat.primeFactorsList_two]
  have two := partsPow Nat.prime_two (Or.inl rfl) a
  have ff := partsPow (by decide : Nat.Prime 53) (Or.inr rfl) e
  have pa : 0 < 2 ^ a := Nat.pow_pos (by decide)
  have pe : 0 < 53 ^ e := Nat.pow_pos (by decide)
  have p2a : 0 < 2 * 2 ^ a := Nat.mul_pos (by decide) pa
  have rhs : (ordinaryParts (2 * 2 ^ a * 53 ^ e * S.prod)).Perm S := calc
    _ ~ ordinaryParts (2 * 2 ^ a * 53 ^ e) ++ ordinaryParts S.prod := partsMul (Nat.mul_pos p2a pe).ne' Spos.ne'
    _ ~ ((ordinaryParts 2 ++ ordinaryParts (2 ^ a)) ++ ordinaryParts (53 ^ e)) ++ S := by
      apply List.Perm.append _ (partsOfOrdinaries primes)
      exact (partsMul p2a.ne' pe.ne').trans
        ((partsMul (by decide : (2 : Nat) ≠ 0) pa.ne').append_right _)
    _ ~ S := by simp [one, two, ff]
  have lhs := partsMul (m := (2 ^ a + 1) * (53 ^ e + 1)) (n := eulerNum S) (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)).ne' numPos.ne'
  rw [← unitary] at rhs
  refine rhs.symm.trans (lhs.trans (List.Perm.append (partsMul (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)) ?_))
  simpa only [eulerNum, List.flatMap_map, Function.comp_def] using partsList posN

end Erdos1052.SplitForestDyadic
