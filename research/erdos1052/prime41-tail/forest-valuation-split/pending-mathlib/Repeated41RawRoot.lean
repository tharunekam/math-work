module
prelude
public import Repeated41RootProducts

@[expose] public section
namespace Repeated41OrdinaryCover

/-- Two occurrences of 5 at the binary root would contradict duplicate-free
ordinary support. This derives the exceptional-prime exclusion from balance. -/
theorem no25_of_balance {a e : ℕ} (P : List ℕ) (unique : P.Nodup)
    (prime : ∀ p ∈ P, p.Prime) (exceptional : ∀ p ∈ P, p ≠ 2 ∧ p ≠ 41)
    (balance : (2^a+1)*(1+41^e)*Repeated41ForestSplit.num P = 2^(a+1)*41^e*P.prod) :
    ¬ 25 ∣ 2^a+1 :=
  Repeated41FactorizationCover.no25_of_balance natFactorization (by decide +kernel : Nat.Prime 5)
    P unique prime exceptional balance

theorem binary_product_of_balance {a e : ℕ} (P : List ℕ) (unique : P.Nodup)
    (prime : ∀ p ∈ P, p.Prime) (exceptional : ∀ p ∈ P, p ≠ 2 ∧ p ≠ 41) (ha : 0 < a)
    (balance : (2^a+1)*(1+41^e)*Repeated41ForestSplit.num P = 2^(a+1)*41^e*P.prod) :
    (binaryRoots a).prod = 2^a+1 :=
  binary_root_product a ha (no25_of_balance P unique prime exceptional balance)
end Repeated41OrdinaryCover
#print axioms Repeated41OrdinaryCover.binary_product_of_balance
