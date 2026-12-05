module
prelude
public import Multi65535
public import MultiplicityPrime
import Init.Omega

@[expose] public section
set_option exponentiation.threshold 1200000
namespace A154258.Bits.Multiplicity.Bound65535

theorem at_least (i : Fin 6) (n : Nat) (lo : lower i ≤ n) (hi : n ≤ 65535) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length=i.val+1 ∧ ∀ p∈ps, PrimeWitness p n := by
  have hit : (cover[i.val+1]).testBit n = true :=
    interval_bits (hi:=65535) (checked_masks i) lo hi
  exact prime_witnesses_of_layer (P:=P) (B:=65535) (qs:=256)
    (cap:=cap) (K:=6) (rows:=rows)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Cert65535.checked_factors checked_rows checked_distinct
    ⟨i.val+1,by omega⟩ hi hit

end A154258.Bits.Multiplicity.Bound65535
#print axioms A154258.Bits.Multiplicity.Bound65535.at_least
