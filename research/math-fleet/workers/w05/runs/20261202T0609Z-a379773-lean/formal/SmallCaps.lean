import Common

namespace A379773

def shortPower (j : ℕ) : ℕ :=
  if j=0 then 8 else if j=1 then 6 else if j=2 then 5 else if j≤4 then 4 else 3

def shortPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
   97,101,103,107,109,113,127,131,137,139]

theorem short_prime_table (i : ℕ) (hi : i < 34) :
    prime i = shortPrimes[i]! := by
  have hnext : ∀ k : Fin 33, scanPrime (shortPrimes[k.val]!+1) shortPrimes[k.val]! =
      shortPrimes[k.val+1]! := by decide +kernel
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prime,ih (by omega)]
    exact hnext ⟨i,by omega⟩

theorem small_prime_gap (r j : ℕ) (hl : 17≤r) (hu : r≤32) (hj : j<16) :
    prime r * prime (r+1) < prime (r-16+j)^shortPower j := by
  have hp : ∀ (k t : Fin 16), shortPrimes[k.val+17]! * shortPrimes[k.val+18]! <
      shortPrimes[k.val+1+t.val]! ^ shortPower t.val := by decide +kernel
  rw [short_prime_table _ (by omega),short_prime_table _ (by omega),short_prime_table _ (by omega)]
  have hh := hp ⟨r-17,by omega⟩ ⟨j,hj⟩
  dsimp only at hh
  simpa only [show r-17+17=r by omega,show r-17+18=r+1 by omega,
    show r-17+1+j=r-16+j by omega] using hh

end A379773
