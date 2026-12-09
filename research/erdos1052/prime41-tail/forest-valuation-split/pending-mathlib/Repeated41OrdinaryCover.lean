module
prelude
public import Mathlib.Data.Nat.Factors
public import Repeated41FactorizationCover

@[expose] public section
namespace Repeated41OrdinaryCover

open Repeated41ForestSplit (num)

/-- Retain all ordinary prime occurrences, including their multiplicities. -/
def ordinary (q : ℕ) : Bool := decide (q ≠ 2 ∧ q ≠ 41)

def ordinaryFactors (m : ℕ) : List ℕ := m.primeFactorsList.filter ordinary

def children (p : ℕ) : List ℕ := ordinaryFactors (p+1)

def binaryRoots (a : ℕ) : List ℕ := ordinaryFactors (2^a+1)

def repeatedRoots (e : ℕ) : List ℕ := ordinaryFactors (1+41^e)

def successorFactors (P : List ℕ) : List ℕ := P.flatMap (fun p => (p+1).primeFactorsList)

/-- The standard natural-number prime factorization, bound directly to Mathlib. -/
def natFactorization : Repeated41FactorizationCover.Factorization where
  prime := Nat.Prime
  factors := Nat.primeFactorsList
  prod h := Nat.prod_primeFactorsList h
  primeFactor h := Nat.prime_of_mem_primeFactorsList h
  unique h hp := Nat.primeFactorsList_unique h hp
  two := Nat.prime_two
  fortyOne := by decide +kernel

theorem allFactors {a e : ℕ} (P : List ℕ) (prime : ∀ p ∈ P, p.Prime)
    (balance : (2^a+1)*(1+41^e)*num P = 2^(a+1)*41^e*P.prod) :
    (List.replicate (a+1) 2 ++ List.replicate e 41 ++ P).Perm
      (((2^a+1).primeFactorsList ++ (1+41^e).primeFactorsList) ++ successorFactors P) :=
  Repeated41FactorizationCover.allFactors natFactorization P prime balance

/-- An exact multiplicity-preserving cover by the roots of both exceptional
factors and by the children of all ordinary primes. -/
theorem cover {a e : ℕ} (P : List ℕ) (prime : ∀ p ∈ P, p.Prime)
    (exceptional : ∀ p ∈ P, p ≠ 2 ∧ p ≠ 41)
    (balance : (2^a+1)*(1+41^e)*num P = 2^(a+1)*41^e*P.prod) :
    P.Perm ((binaryRoots a ++ repeatedRoots e) ++ P.flatMap children) :=
  Repeated41FactorizationCover.cover natFactorization P prime exceptional balance

end Repeated41OrdinaryCover
#print axioms Repeated41OrdinaryCover.cover
