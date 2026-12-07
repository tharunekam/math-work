import GrowingSquareMenu
import FibonacciTwoAdic

namespace SunA154258.CoprimeFibonacciMenu
open GrowingSquareMenu FibonacciTwoAdic

/-- Positive nonsquare shifts of the registered form F_i−1, all divisible by
the same prescribed small primes. The number of different shifts is arbitrary. -/
theorem fibonacci_offsets (G K : ℕ) :
    ∃ D : Finset ℕ, D.card=K ∧
      (∀ d∈D, 0<d ∧ (¬∃ x : ℕ, d=x^2) ∧ ∃ i : ℕ, 2<i ∧ d+1=Nat.fib i) ∧
      (∀ d∈D, ∀ p, p.Prime → p≤G → p∣d) := by
  classical
  let P := G.factorial
  letI : NeZero P := ⟨Nat.factorial_ne_zero _⟩
  obtain ⟨L,lp,period⟩ := one_progression P
  let idx (j : ℕ) := 12*L^2*(2*j+1)+2
  let disp (j : ℕ) := Nat.fib (idx j)-1
  have index_gt (j : ℕ) : 2<idx j := by
    have positive : 0<12*L^2*(2*j+1) := by positivity
    dsimp [idx]
    omega
  have growing (j : ℕ) : 1<Nat.fib (idx j) := by
    simpa using (Nat.fib_lt_fib (m:=2) (by decide)).2 (index_gt j)
  have mono : StrictMono disp := by
    intro i j h
    have shifted : 12*L^2*(2*i+1)<12*L^2*(2*j+1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    have ff : Nat.fib (idx i)<Nat.fib (idx j) := Nat.fib_add_two_strictMono shifted
    have fi := growing i
    dsimp [disp]
    omega
  obtain ⟨e,u,ou,fac⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt lp)
  have nonsquare_shift (j : ℕ) : ¬∃ x : ℕ, disp j=x^2 := by
    have oj : Odd (2*j+1) := ⟨j,rfl⟩
    obtain ⟨w,hw⟩ := (ou.pow 2).mul oj
    have re : idx j=12*2^(2*e)*(2*w+1)+2 := by
      dsimp [idx]
      calc
        12*L^2*(2*j+1)+2 = 12*(2^e)^2*(u^2*(2*j+1))+2 := by rw [fac]; ring
        _ = 12*2^(2*e)*(2*w+1)+2 := by rw [hw,← pow_mul,Nat.mul_comm e 2]
    apply nonsquare_of_odd_valuation
    change Odd (padicValNat 2 (Nat.fib (idx j)-1))
    rw [re,exact_valuation]
    exact ⟨e+1,by omega⟩
  let D := (Finset.range K).image disp
  refine ⟨D,by simp only [D,Finset.card_image_of_injective _ mono.injective,Finset.card_range],?_,?_⟩
  · intro d hd
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
    have grow := growing j
    refine ⟨by dsimp [disp]; omega,nonsquare_shift j,idx j,index_gt j,?_⟩
    dsimp [disp]
    omega
  · intro d hd p prime low
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
    have ix : idx j=(12*L*(2*j+1))*L+2 := by dsimp [idx]; ring
    have congr : Nat.fib (idx j)≡1 [MOD P] := by rw [ix]; exact period _
    have one : 1≤Nat.fib (idx j) := Nat.le_of_lt (growing j)
    have dvd : P∣disp j := (Nat.modEq_iff_dvd' one).mp congr.symm
    exact (Nat.dvd_factorial prime.pos low).trans dvd

#print axioms fibonacci_offsets
end SunA154258.CoprimeFibonacciMenu
