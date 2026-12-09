module
prelude
public import QROriginal
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.DivMod.Lemmas
public import Init.Omega
public import Init.Tactics
public import Init.RCases

@[expose] public section
namespace BinaryQR

private theorem at_five {q d : Nat} (shape : q=4*d+1) (odd : ∃ v : Nat, d=2*v+1) :
    (if q%2=0 then (0:Int) else if q%8=1 ∨ q%8=7 then 1 else -1) = -1 := by
  obtain ⟨v,hv⟩ := odd
  apply Eq.trans (if_neg (by omega))
  exact if_neg (by omega)

private theorem not_two {q d : Nat} (shape : q=4*d+1) : q≠2 := by omega

theorem sign {q d : Nat} (prime : Nat.Prime q) (shape : q=4*d+1)
    (odd : ∃ v : Nat, d=2*v+1) : @legendreSym q (Fact.mk prime) 2 = (-1 : Int) :=
  (@legendreSym.at_two q (Fact.mk prime) (not_two shape)).trans
    ((ZMod.χ₈_nat_eq_if_mod_eight q).trans (at_five shape odd))
end BinaryQR
