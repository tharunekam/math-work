import Repeated53Levels
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

/-! Prime successor certificates in a unitary perfect number, with any set of exceptional primes. -/
namespace UnitaryOrdinaryPaths

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (mem_pf odd_dvd single_dvd pair_dvd)

def follows (good : List ℕ) (p finish : ℕ) : List ℕ → Bool
  | [] => decide (p = finish)
  | s :: rest => decide (s ∈ good ∧ s ∣ p + 1) && follows good s finish rest

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {good : List ℕ}
    (ordinary : ∀ p ∈ good, p.Prime ∧ p ≠ 2 ∧ ¬ p^2 ∣ n)

include h ordinary

private theorem simple {p : ℕ} (mem : p ∈ good) (pn : p ∣ n) : n.factorization p = 1 := by
  obtain ⟨prime, _, square⟩ := ordinary p mem
  have pos := (prime.dvd_iff_one_le_factorization h.2.ne').mp pn
  have small : ¬ 2 ≤ n.factorization p :=
    fun le => square ((prime.pow_dvd_iff_le_factorization h.2.ne').mpr le)
  omega

private theorem follow {p finish : ℕ} (xs : List ℕ) (start : p ∈ good) (pn : p ∣ n)
    (valid : follows good p finish xs = true) : finish ∈ good ∧ finish ∣ n := by
  induction xs generalizing p with
  | nil =>
    simp only [follows, decide_eq_true_eq] at valid
    subst finish
    exact ⟨start, pn⟩
  | cons s xs ih =>
    simp only [follows, Bool.and_eq_true_iff, decide_eq_true_eq] at valid
    obtain ⟨⟨mem, step⟩, rest⟩ := valid
    have form := single_dvd h (mem_pf h.2.ne' (ordinary p start).1 pn)
    rw [simple h ordinary start pn, pow_one, Nat.add_comm 1] at form
    obtain ⟨sp, s2, _⟩ := ordinary s mem
    exact ih (p := s) mem (odd_dvd ((Nat.coprime_primes sp Nat.prime_two).mpr s2)
      (step.trans form)) rest

omit h in
private theorem forbidden {r : ℕ} (mem : r ∈ good) (d : r^2 ∣ 2*n) : False := by
  obtain ⟨rp, r2, square⟩ := ordinary r mem
  exact square (odd_dvd (((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2) d)

omit ordinary in
/-- A prime factor of an odd-power divisor of the unitary sum divides the number. -/
theorem seed {b m q : ℕ} (bp : b.Prime) (bn : b ∣ n) (qp : q.Prime) (q2 : q ≠ 2)
    (level : n.factorization b % (2*m) = m) (root : q ∣ b^m+1) : q ∣ n := by
  let e := n.factorization b
  have he : e = m * (2*(e/(2*m))+1) := by
    have div := Nat.div_add_mod e (2*m)
    change e % (2*m) = m at level
    rw [level] at div
    calc e = 2*m*(e/(2*m))+m := div.symm
         _ = _ := by ring
  have odd : Odd (2*(e/(2*m))+1) := ⟨e/(2*m), rfl⟩
  have power := Odd.nat_add_dvd_pow_add_pow (b^m) 1 odd
  rw [one_pow, ← pow_mul, ← he] at power
  have form := single_dvd h (mem_pf h.2.ne' bp bn)
  exact odd_dvd ((Nat.coprime_primes qp Nat.prime_two).mpr q2)
    ((root.trans power).trans (by simpa only [Nat.add_comm 1] using form))

/-- A single terminal component supplies a square of a prime known to be simple. -/
theorem square {q p r : ℕ} (xs : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (qn : q ∣ n) (route : follows good q p xs = true) (divisor : r^2 ∣ p+1) : False := by
  obtain ⟨mem, pn⟩ := follow h ordinary xs qm qn route
  have form := single_dvd h (mem_pf h.2.ne' (ordinary p mem).1 pn)
  rw [simple h ordinary mem pn, pow_one, Nat.add_comm 1] at form
  exact forbidden ordinary rm (divisor.trans form)

/-- Two distinct terminal components supply the same prime known to be simple. -/
theorem collision {q p s r : ℕ} (xs ys : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (qn : q ∣ n) (left : follows good q p xs = true) (right : follows good q s ys = true)
    (distinct : p ≠ s) (dp : r ∣ p+1) (ds : r ∣ s+1) : False := by
  obtain ⟨mp,pn⟩ := follow h ordinary xs qm qn left
  obtain ⟨ms,sn⟩ := follow h ordinary ys qm qn right
  have form := pair_dvd h (mem_pf h.2.ne' (ordinary p mp).1 pn)
    (mem_pf h.2.ne' (ordinary s ms).1 sn) distinct
  rw [simple h ordinary mp pn, simple h ordinary ms sn, pow_one, pow_one] at form
  have both : r^2 ∣ (1+p)*(1+s) := by simpa only [sq, Nat.add_comm 1] using mul_dvd_mul dp ds
  exact forbidden ordinary rm (both.trans form)

end UnitaryOrdinaryPaths
