module
prelude
public import PrimeOrderKernel
public import PrimeOrderFacts
public import TwoLiftAllocation

public section

namespace Erdos39.LiftedPrime

open PrimeOrderKernel PrimeOrderFacts

/-- A fully checked chain of large prime-order residues for the lifted horizon. -/
theorem prime : PrimeDivisors 775000000000019 := by
  have first : PrimeDivisors 7787083 := @large_order_certificate 7787083 1297847 64
    (by decide) small_prime (by decide) first_power (by decide)
  have second : PrimeDivisors 327057487 := @large_order_certificate 327057487 7787083 255556773
    (by decide) first (by decide) second_power (by decide)
  exact @large_order_certificate 775000000000019 327057487 410944024972117 (by decide) second (by decide) third_power (by decide)

/-- The verified modulus discharges the primality and parity inputs in the
ordered-pair uniqueness theorem for the actual 124-scale slope. -/
theorem actual_pair_unique {B : Type}
    (origin : B → Int) (chosen : B → Int → Prop)
    (hrank : ∀ {k i}, chosen k i → 0≤i ∧ i<2*(775000000000019:Int))
    (hdigit : ∀ {k i}, chosen k i →
      TwoLiftGap.low 775000000000019 (origin k) i<376000000000000)
    (hdisjoint : ∀ {k l i a}, chosen k i → chosen l a →
      i%(775000000000019:Int)=a%(775000000000019:Int) → k=l)
    {k l : B} {i j a b : Int} (hi : chosen k i) (hj : chosen k j)
    (ha : chosen l a) (hb : chosen l b) (hpos : j<i)
    (he : TwoLiftGap.mark 376000000000000 775000000000019 (origin k) i-
      TwoLiftGap.mark 376000000000000 775000000000019 (origin k) j =
      TwoLiftGap.mark 376000000000000 775000000000019 (origin l) a-
      TwoLiftGap.mark 376000000000000 775000000000019 (origin l) b) :
    k=l ∧ i=a ∧ j=b :=
  TwoLiftGap.allocated_pair_unique (p:=775000000000019) (c:=376000000000000)
    prime (by decide) (by decide) (by decide) (by decide) (by decide) origin chosen hrank hdigit hdisjoint hi hj ha hb hpos he

end Erdos39.LiftedPrime
