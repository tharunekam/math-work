import DyadicPrimeSupply
import FibonacciShiftGrid
import Mathlib.Combinatorics.Pigeonhole

namespace SunMultiplicity
open Finset

set_option maxHeartbeats 0

/-- Arbitrarily large inputs of each parity have arbitrarily many distinct odd
prime summands, with both Fibonacci indices exceeding the prescribed threshold. -/
theorem many_distinct_prime_summands (B N e : ℕ) (he : e ≤ 1) :
    ∃ n : ℕ, N < n ∧ n % 2 = e ∧ ∃ P : Finset ℕ, B < P.card ∧
      ∀ p ∈ P, Nat.Prime p ∧ Odd p ∧ ∃ s t : ℕ, N < s ∧ N < t ∧
        1 < s ∧ 1 < t ∧ Odd (Nat.fib s) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
  classical
  let k := 200*(B+2)+N+1
  let X := 2^(40*k+1)
  let primes := (range (X+1)).filter Nat.Prime
  let A := primes ×ˢ (range k ×ˢ range k)
  let T := range (2*X+1)
  let f := fun x : ℕ × ℕ × ℕ => x.1 + gridShift k e x.2.1 x.2.2
  have hk : 200*(B+2) ≤ k := by dsimp [k]; omega
  have kN : N < k := by dsimp [k]; omega
  have xpos : 0 < X := by dsimp [X]; positivity
  have twopow : X = 2^(40*k)*2 := by dsimp [X]; rw [pow_succ]
  have supply : 2^(40*k) ≤ (40*k+1)*primes.card := dyadic_prime_supply (40*k)
  have prime_pos : 0 < primes.card := by
    by_contra! no
    have z : primes.card = 0 := by omega
    rw [z, Nat.mul_zero] at supply
    have positive : 0 < (2:ℕ)^(40*k) := by positivity
    omega
  have space : 2*X+1 ≤ (160*k+5)*primes.card := by
    rw [twopow]
    have scaled : 4 * 2^(40*k) ≤ 4 * ((40*k+1)*primes.card) :=
      Nat.mul_le_mul_left 4 supply
    have one : 1 ≤ primes.card := by omega
    calc
      2 * (2^(40*k)*2) + 1 = 4 * 2^(40*k) + 1 := by ring
      _ ≤ 4 * ((40*k+1)*primes.card) + primes.card := Nat.add_le_add scaled one
      _ = (160*k+5)*primes.card := by ring
  have weight : (160*k+5)*(B+1) < k*k := by
    have product_bound := Nat.mul_le_mul_left k hk
    have positive_k : 0 < k := by omega
    have short : 5*(B+1) ≤ k := by omega
    nlinarith [Nat.zero_le (k*B)]
  have counts : T.card*(B+1) < A.card := by
    change (range (2*X+1)).card*(B+1) < (primes ×ˢ (range k ×ˢ range k)).card
    simp only [Finset.card_range, Finset.card_product]
    calc
      (2*X+1)*(B+1) ≤ ((160*k+5)*primes.card)*(B+1) := Nat.mul_le_mul_right _ space
      _ = primes.card*((160*k+5)*(B+1)) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left weight prime_pos
  have maps : ∀ x ∈ A, f x ∈ T := by
    rintro ⟨p,i,j⟩ hx
    obtain ⟨hp, hpairs⟩ := Finset.mem_product.mp hx
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hpairs
    have pb := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have shift := grid_upper (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
    apply Finset.mem_range.mpr
    dsimp [f]
    omega
  obtain ⟨n, _, many⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps counts
  let S := A.filter (fun x => f x = n)
  have cardS : B+1 < S.card := many
  have inj : Set.InjOn (Prod.fst : ℕ × ℕ × ℕ → ℕ) (S : Set (ℕ × ℕ × ℕ)) := by
    rintro ⟨p,i,j⟩ hx ⟨q,i',j'⟩ hy h
    change p=q at h
    subst q
    obtain ⟨hxA,hxN⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyA,hyN⟩ := Finset.mem_filter.mp hy
    have hj := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hxA).2).2
    have hj' := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hyA).2).2
    change p + gridShift k e i j = n at hxN
    change p + gridShift k e i' j' = n at hyN
    obtain ⟨rfl,rfl⟩ := grid_injective hj hj' he (Nat.add_left_cancel (hxN.trans hyN.symm))
    rfl
  let P := (S.image Prod.fst).erase 2
  have card_image : (S.image Prod.fst).card = S.card := Finset.card_image_of_injOn inj
  have cardP : B < P.card := by
    by_cases two : 2 ∈ S.image Prod.fst
    · have er := Finset.card_erase_add_one two
      change B < ((S.image Prod.fst).erase 2).card
      omega
    · simpa [P, Finset.erase_eq_of_notMem two, card_image] using (show B < S.card by omega)
  have reps (p : ℕ) (hp : p ∈ P) :
      Nat.Prime p ∧ Odd p ∧ ∃ s t : ℕ, N < s ∧ N < t ∧ 1 < s ∧ 1 < t ∧
        Odd (Nat.fib s) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n ∧ Nat.fib t % 2 = e := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    obtain ⟨⟨q,i,j⟩,hx,hq⟩ := Finset.mem_image.mp mem
    change q=p at hq
    subst q
    obtain ⟨ha,eq⟩ := Finset.mem_filter.mp hx
    have pr := (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
    refine ⟨pr, pr.odd_of_ne_two ne, ordinaryIndex k i, squaredIndex k j e, ?_, ?_, ?_, ?_,
      ordinary_odd _ _, ?_, squared_parity _ _ _ he⟩
    · dsimp [ordinaryIndex]; omega
    · dsimp [squaredIndex]; omega
    · dsimp [ordinaryIndex]; omega
    · dsimp [squaredIndex]; omega
    · simpa [f,gridShift,Nat.add_assoc] using eq
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  obtain ⟨_, op, s, t, hs, _, ls, _, os, eq, et⟩ := reps p hp
  have below : N < n := by
    have fs := Nat.le_fib_add_one s
    have pp : 0 < p := (reps p hp).1.pos
    omega
  have parity : n % 2 = e := by
    have po := Nat.odd_iff.mp op
    have so := Nat.odd_iff.mp os
    have sq : Nat.fib t ^ 2 % 2 = e := by
      rw [Nat.pow_mod,et]
      interval_cases e <;> decide
    rw [← eq, Nat.add_mod, sq]
    rw [Nat.add_mod p (Nat.fib s), po, so]
    omega
  refine ⟨n,below,parity,P,cardP,?_⟩
  intro p hp
  obtain ⟨pr,op,s,t,hs,ht,ls,lt,os,eq,_⟩ := reps p hp
  exact ⟨pr,op,s,t,hs,ht,ls,lt,os,eq⟩

#print axioms many_distinct_prime_summands
end SunMultiplicity
