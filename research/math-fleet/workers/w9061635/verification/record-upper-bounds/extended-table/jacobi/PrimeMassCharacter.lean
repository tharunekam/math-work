import Mathlib

namespace WilsonOneSided
open Finset

/-- An arbitrarily large reciprocal mass is available beyond every fixed
cutoff. Iterating Erdős's finite half-mass estimate supplies explicit
disjoint prime blocks and does not require an analytic prime-counting
asymptotic. -/
theorem finite_prime_mass (steps N : ℕ) :
    ∃ B : Finset ℕ, (∀ p ∈ B,p.Prime ∧ N < p) ∧
      (steps:ℝ)/2 ≤ ∑ p ∈ B,1/(p:ℝ) := by
  induction steps generalizing N with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ s ih =>
    let k := N+1
    let L := 4^(k.primesBelow.card+1)
    let P := L.succ.primesBelow\k.primesBelow
    have half : 1/2 ≤ ∑ p ∈ P,1/(p:ℝ) := one_half_le_sum_primes_ge_one_div k
    have primeP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ N < p ∧ p ≤ L := by
      obtain ⟨hi,lo⟩ := mem_sdiff.mp hp
      have pr := Nat.prime_of_mem_primesBelow hi
      have upper : p < L.succ := (mem_filter.mp hi).1 |> mem_range.mp
      have lower : ¬p < k := fun h => lo (mem_filter.mpr ⟨mem_range.mpr h,pr⟩)
      have : p ≥ N+1 := Nat.le_of_not_gt lower
      exact ⟨pr,by omega,by omega⟩
    obtain ⟨B,good,weight⟩ := ih (max L N)
    have dis : Disjoint P B := by
      apply disjoint_left.mpr
      intro p hp hb
      have a := (primeP p hp).2.2
      have b := (good p hb).2
      have l := Nat.le_max_left L N
      omega
    refine ⟨P∪B,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact ⟨(primeP p h).1,(primeP p h).2.1⟩
      · exact ⟨(good p h).1,(Nat.le_max_right _ _).trans_lt (good p h).2⟩
    · rw [Finset.sum_union dis]
      push_cast
      linarith

/-- Choose one prime denominator for the quadratic character. It is congruent
to −1 modulo both eight and every prescribed odd prime. All reciprocities are
therefore fixed by their two residue classes modulo four. -/
theorem prime_character (B : Finset ℕ) (prime : ∀ p ∈ B,p.Prime) (odd : 2 ∉ B) :
    ∃ Q : ℕ, Q.Prime ∧ Q ≠ 2 ∧ Q ∉ B ∧ jacobiSym (-1) Q = -1 ∧
      ∀ p ∈ insert 2 B,jacobiSym (p:ℤ) Q=1 := by
  classical
  let M := ∏ p ∈ B,p
  have Mpos : 0 < M := Finset.prod_pos (fun p hp => (prime p hp).pos)
  obtain ⟨Q,big,Qpr,Qmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq (8*M+1)
    (q:=8*M) (a:=(-1:ℤ)) (by positivity) (by exact ⟨-1,0,by ring⟩)
  have mod8 : (Q:ℤ) ≡ -1 [ZMOD (8:ℤ)] :=
    Qmod.of_dvd (by exact_mod_cast (dvd_mul_right 8 M))
  have Q8 : Q%8=7 := by
    change (Q:ℤ)%8=(-1:ℤ)%8 at mod8
    norm_num at mod8
    exact_mod_cast mod8
  have Q4 : Q%4=3 := by omega
  have Qo : Odd Q := Nat.odd_iff.mpr (by omega)
  have negative : jacobiSym (-1) Q = -1 := by
    rw [jacobiSym.mod_right (-1) Qo]
    norm_num [Q4]
  have outside : Q ∉ B := by
    intro member
    have b := Nat.le_of_dvd Mpos (Finset.dvd_prod_of_mem id member)
    change Q ≤ M at b
    omega
  refine ⟨Q,Qpr,by omega,outside,negative,?_⟩
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · rw [jacobiSym.mod_right' 2 Qo]
    norm_num [Q8]
  have po := (prime p hp).eq_two_or_odd'.resolve_left (fun eq => odd (eq ▸ hp))
  have hdiv : p ∣ 8*M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) 8
  have hclass : (Q:ℤ) ≡ -1 [ZMOD (p:ℤ)] := Qmod.of_dvd (by exact_mod_cast hdiv)
  have qp := jacobiSym.mod_left' hclass
  have parity : p%2=1 := Nat.odd_iff.mp po
  have modFour : p%4=1 ∨ p%4=3 := by omega
  rcases modFour with m1 | m3
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four m1 Qo,qp,jacobiSym.mod_right (-1) po]
    norm_num [m1]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four m3 Q4,qp,jacobiSym.mod_right (-1) po]
    norm_num [m3]

#print axioms finite_prime_mass
#print axioms prime_character
end WilsonOneSided
