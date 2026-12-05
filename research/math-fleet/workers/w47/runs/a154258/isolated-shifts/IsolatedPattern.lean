module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Fib.Basic

public section
namespace A154258.Isolated

private theorem not_prime_of_divisor {u v : ℕ} (hd : u ∣ v) (h2 : 2 ≤ u) (hlt : u < v) :
    ¬ v.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

/-- For any fixed radius there are arbitrarily large primes with no other prime
in their entire symmetric neighborhood of that radius. -/
theorem isolated_primes (D B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ Odd p ∧
      ∀ q : ℕ, q.Prime → q ≤ p + D → p ≤ q + D → q = p := by
  let K := (D+3).factorial
  let M := 2*K
  have hk : 3 ≤ K := Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.dvd_factorial (by decide : 0 < 3) (by omega : 3 ≤ D + 3))
  have hm : 6 ≤ M := by dsimp [M]; omega
  have hm2 : 2 ∣ M := by exact ⟨K,rfl⟩
  have hc1 : (M+1).Coprime M := by
    rw [Nat.add_comm, Nat.coprime_add_self_left]
    exact Nat.coprime_one_left _
  have hc2 : (M+1).Coprime (M-1) := by
    rw [show M+1 = 2 + (M-1) by omega, Nat.coprime_add_self_left]
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    omega
  have hc : (M+1).Coprime (M*(M-1)) := Nat.coprime_mul_iff_right.mpr ⟨hc1,hc2⟩
  have hpos : M*(M-1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨p,hpB,hp,hr⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (B+2*M+3*D+10) hpos hc
  have hr1 : p ≡ 1 [MOD M] := by
    apply (hr.of_dvd (show M ∣ M*(M-1) from dvd_mul_right ..)).trans
    rw [Nat.add_comm]
    exact Nat.add_modEq_left_iff.mpr (dvd_refl M)
  have hr2 : p ≡ 2 [MOD M-1] := by
    apply (hr.of_dvd (show M-1 ∣ M*(M-1) from dvd_mul_left ..)).trans
    rw [show M+1=2+(M-1) by omega]
    exact Nat.add_modEq_left_iff.mpr (dvd_refl _)
  have d1 : M ∣ p-1 := (Nat.modEq_iff_dvd' (by omega)).mp hr1.symm
  have d2 : M-1 ∣ p-2 := (Nat.modEq_iff_dvd' (by omega)).mp hr2.symm
  have ds (j : ℕ) (hj : 0 < j) (hD : j ≤ D+1) : j ∣ p-1 :=
    (Nat.dvd_factorial hj (by omega : j ≤ D+3)).trans ((dvd_mul_left K 2).trans d1)
  refine ⟨p,by omega,hp,hp.odd_of_ne_two (by omega),?_⟩
  intro q hq hupper hlower
  rcases lt_trichotomy q p with hleft | hequal | hright
  · let j := p-q
    have hj : 0 < j := by dsimp [j]; omega
    have hjD : j ≤ D := by dsimp [j]; omega
    have hqj : q = p-j := by dsimp [j]; omega
    by_cases h1 : j=1
    · have hd : 2 ∣ q := by rw [hqj,h1]; exact hm2.trans d1
      exact (not_prime_of_divisor hd (by decide) (by omega) hq).elim
    by_cases h2 : j=2
    · have hd : M-1 ∣ q := by simpa only [hqj,h2] using d2
      exact (not_prime_of_divisor hd (by omega) (by omega) hq).elim
    have hd : j-1 ∣ q := by
      rw [show q=(p-1)-(j-1) by omega]
      exact Nat.dvd_sub (ds (j-1) (by omega) (by omega)) (dvd_refl _)
    exact (not_prime_of_divisor hd (by omega) (by omega) hq).elim
  · exact hequal
  · let j := q-p
    have hj : 0 < j := by dsimp [j]; omega
    have hjD : j ≤ D := by dsimp [j]; omega
    have heq : q = (p-1)+(j+1) := by dsimp [j]; omega
    have hd : j+1 ∣ q := by
      rw [heq]
      exact Nat.dvd_add (ds (j+1) (by omega) (by omega)) (dvd_refl _)
    exact (not_prime_of_divisor hd (by omega) (by omega) hq).elim

def Admissible (d : ℕ) : Prop := ∃ s t : ℕ, 1 < s ∧ 1 < t ∧
  (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ Nat.fib s + Nat.fib t ^ 2 = d

def BoundedRep (D n : ℕ) : Prop := ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
  (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ Nat.fib s + Nat.fib t ^ 2 ≤ D ∧
  p + Nat.fib s + Nat.fib t ^ 2 = n

/-- Infinitely many translates of the full shift pattern.  The same prime
works at every offset from zero through D, and is the only possible prime for
any representation within that cutoff. -/
theorem repeat_pattern (D B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ Odd p ∧
      (∀ d ≤ D, BoundedRep D (p+d) ↔ Admissible d) ∧
      (∀ d c q : ℕ, d ≤ D → c ≤ D → q.Prime → q+c=p+d → q=p ∧ c=d) := by
  obtain ⟨p,hpB,hp,ho,isol⟩ := isolated_primes D B
  have unique (d c q : ℕ) (hd : d ≤ D) (hc : c ≤ D) (hq : q.Prime)
      (h : q+c=p+d) : q=p ∧ c=d := by
    have eq := isol q hq (by omega) (by omega)
    exact ⟨eq,by omega⟩
  refine ⟨p,hpB,hp,ho,?_,unique⟩
  intro d hd
  constructor
  · rintro ⟨q,s,t,hq,_,hs,ht,hodd,hc,h⟩
    exact ⟨s,t,hs,ht,hodd,(unique d _ q hd hc hq (by omega)).2⟩
  · rintro ⟨s,t,hs,ht,hodd,h⟩
    exact ⟨p,s,t,hp,ho,hs,ht,hodd,by omega,by omega⟩

/-- Every admissible Fibonacci shift is the exact least distance from a large
represented input to a prime, for arbitrarily large represented inputs. -/
theorem least_shift_recurs {d : ℕ} (had : Admissible d) (B : ℕ) :
    ∃ n > B, BoundedRep d n ∧ ∀ q c : ℕ, q.Prime → q+c=n → d ≤ c := by
  obtain ⟨p,hpB,_,_,pattern,unique⟩ := repeat_pattern d B
  refine ⟨p+d,by omega,(pattern d (by omega)).mpr had,?_⟩
  intro q c hq heq
  by_contra! h
  have hh := (unique d c q (by omega) (by omega) hq heq).2
  omega

end A154258.Isolated

#print axioms A154258.Isolated.isolated_primes
#print axioms A154258.Isolated.repeat_pattern
#print axioms A154258.Isolated.least_shift_recurs
