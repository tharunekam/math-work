module
prelude
public import Multi1000000
public import MultiplicityPrime
public import TrialMillion
import Init.Omega

@[expose] public section
set_option exponentiation.threshold 1200000
namespace A154258.Bits.Multiplicity.Bound1000000

theorem at_least (i : Fin 6) (n : Nat) (lo : lower i ≤ n) (hi : n ≤ 1000000) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length=i.val+1 ∧ ∀ p∈ps, PrimeWitness p n := by
  have hit : (cover[i.val+1]).testBit n = true :=
    interval_bits (hi:=1000000) (checked_masks i) lo hi
  exact prime_witnesses_of_layer (P:=P) (B:=1000000) (qs:=1001)
    (cap:=cap) (K:=6) (rows:=rows)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Cert1000000.Basis.checked_factors checked_rows checked_distinct
    ⟨i.val+1,by omega⟩ hi hit

end A154258.Bits.Multiplicity.Bound1000000
#print axioms A154258.Bits.Multiplicity.Bound1000000.at_least
