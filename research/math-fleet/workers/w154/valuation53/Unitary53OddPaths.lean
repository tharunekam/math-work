import Repeated53Levels
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R3

/-! Soundness of finite odd-prime successor paths at arbitrary divisibility classes
of the exponent of 53. The unitary divisibility lemmas are from the canonical
repeated-53 reduction. -/
namespace Unitary53OddPaths

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (fac_one mem_pf odd_dvd single_dvd pair_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R3
  (chain_step)

def follows (good : List ℕ) (p finish : ℕ) : List ℕ → Bool
  | [] => decide (p = finish)
  | s :: rest => decide (s ∈ good ∧ s ∣ p+1) && follows good s finish rest

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    {good : List ℕ} (ordinary : ∀ p ∈ good, p.Prime ∧ p ≠ 2 ∧ p ≠ 53)

private theorem follow {p finish : ℕ} (xs : List ℕ) (start : p ∈ good) (pn : p ∣ n)
    (valid : follows good p finish xs = true) : finish ∈ good ∧ finish ∣ n := by
  induction xs generalizing p with
  | nil =>
    simp only [follows, decide_eq_true_eq] at valid
    subst finish
    exact ⟨start, pn⟩
  | cons s xs ih =>
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨mem, step⟩, rest⟩ := valid
    obtain ⟨pp,p2,p53⟩ := ordinary p start
    obtain ⟨sp,s2,_⟩ := ordinary s mem
    exact ih (p := s) mem (chain_step h unique pp p2 p53 pn sp s2 step) rest

private theorem odd_power {e m : ℕ} (level : e % (2*m) = m) : 53^m+1 ∣ 1+53^e := by
  have div := Nat.div_add_mod e (2*m)
  rw [level] at div
  have he : e = m * (2*(e/(2*m))+1) := by
    calc e = 2*m*(e/(2*m))+m := div.symm
         _ = _ := by ring
  have odd : Odd (2*(e/(2*m))+1) := ⟨e/(2*m), rfl⟩
  have v := Odd.nat_add_dvd_pow_add_pow (53^m) 1 odd
  rw [one_pow, ← pow_mul, ← he] at v
  rwa [Nat.add_comm 1]

private theorem seed {m q : ℕ} (qm : q ∈ good) (divisor : q ∣ 53^m+1)
    (level : n.factorization 53 % (2*m) = m) : q ∣ n := by
  obtain ⟨qp,q2,_⟩ := ordinary q qm
  have h53 : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  have form := single_dvd h (mem_pf h.2.ne' (by norm_num : Nat.Prime 53) h53)
  exact odd_dvd ((Nat.coprime_primes qp Nat.prime_two).mpr q2)
    ((divisor.trans (odd_power level)).trans form)

private theorem simple {p : ℕ} (m : p ∈ good) (pn : p ∣ n) :
    n.factorization p = 1 := by
  obtain ⟨pp,p2,p53⟩ := ordinary p m
  exact fac_one h.2.ne' unique (mem_pf h.2.ne' pp pn) p2 p53

private theorem forbidden {r : ℕ} (rm : r ∈ good) (divisor : r^2 ∣ 2*n) : False := by
  obtain ⟨rp,r2,r53⟩ := ordinary r rm
  have cop := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2
  exact r53 ((unique r).mp ⟨rp,r2,odd_dvd cop divisor⟩)

/-- A squared ordinary divisor in the last successor rules out the entire class of odd multiples of m. -/
theorem square_path {m q p r : ℕ} (xs : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (route : follows good q p xs = true) (square : r^2 ∣ p+1) (modular : q ∣ 53^m+1) :
    n.factorization 53 % (2*m) ≠ m := by
  intro level
  obtain ⟨mem,pn⟩ := follow h unique ordinary xs qm (seed h unique ordinary qm modular level) route
  have v := single_dvd h (mem_pf h.2.ne' (ordinary p mem).1 pn)
  rw [simple h unique ordinary mem pn, pow_one, Nat.add_comm 1] at v
  exact forbidden unique ordinary rm (square.trans v)

/-- Two different terminal primes supplying the same odd prime force its square. -/
theorem meeting_paths {m q p s r : ℕ} (xs ys : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (left : follows good q p xs = true) (right : follows good q s ys = true)
    (distinct : p ≠ s) (dp : r ∣ p+1) (ds : r ∣ s+1) (modular : q ∣ 53^m+1) :
    n.factorization 53 % (2*m) ≠ m := by
  intro level
  have qn := seed h unique ordinary qm modular level
  obtain ⟨mp,pn⟩ := follow h unique ordinary xs qm qn left
  obtain ⟨ms,sn⟩ := follow h unique ordinary ys qm qn right
  have v := pair_dvd h (mem_pf h.2.ne' (ordinary p mp).1 pn)
    (mem_pf h.2.ne' (ordinary s ms).1 sn) distinct
  rw [simple h unique ordinary mp pn, simple h unique ordinary ms sn, pow_one, pow_one] at v
  have both : r^2 ∣ (1+p)*(1+s) := by simpa only [sq, Nat.add_comm 1] using mul_dvd_mul dp ds
  exact forbidden unique ordinary rm (both.trans v)

end Unitary53OddPaths
