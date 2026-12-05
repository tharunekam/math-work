module

public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Data.Nat.Bits

@[expose] public section
namespace A154258.Block.Lucas

def powBits (p a : Nat) : List Bool → Nat
  | [] => 1
  | b :: rest =>
    let x := powBits p a rest
    if b then x*x*a % p else x*x % p

theorem cast_powBits (p a e : Nat) :
    (powBits p a e.bits : ZMod p) = (a : ZMod p)^e := by
  induction e using Nat.binaryRec' with
  | zero => simp [powBits]
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    cases b <;> simp [powBits, ZMod.natCast_mod, Nat.bit_val, two_mul,
      pow_add, ih]

def remainder (p a e : Nat) : Nat :=
  powBits p a e.bits % p

theorem val_pow (p a e : Nat) :
    ((a : ZMod p)^e).val = remainder p a e := by
  rw [← cast_powBits, ZMod.val_natCast]
  rfl

inductive PrimeList : List Nat → Prop
  | nil : PrimeList []
  | cons {q : Nat} {qs : List Nat} : q.Prime → PrimeList qs → PrimeList (q :: qs)

theorem PrimeList.mem_of_dvd_prod {P : List Nat} (h : PrimeList P) {q : Nat}
    (hq : q.Prime) (hd : q ∣ P.prod) : q ∈ P := by
  induction h with
  | nil => simp only [List.prod_nil, Nat.dvd_one] at hd; exact (hq.ne_one hd).elim
  | @cons a rest ha _ ih =>
    rcases hq.dvd_mul.mp (show q ∣ a * rest.prod from hd) with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq ha).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih h))

/-- A complete prime factorization of p-1 and one Lucas witness certify p. -/
theorem prime_of_checks (p a : Nat) (P : List Nat) (hp : 1 < p)
    (hf : PrimeList P) (hprod : P.prod = p-1) (hone : remainder p a (p-1) = 1)
    (hproper : P.all (fun q => decide (remainder p a ((p-1)/q) ≠ 1)) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · apply (ZMod.val_eq_one hp _).mp
    rwa [val_pow]
  · intro q hq hdiv heq
    rw [← hprod] at hdiv
    have hmem := hf.mem_of_dvd_prod hq hdiv
    have hne := of_decide_eq_true (List.all_eq_true.mp hproper q hmem)
    exact hne ((val_pow p a ((p-1)/q)).symm.trans ((ZMod.val_eq_one hp _).mpr heq))

end A154258.Block.Lucas

#print axioms A154258.Block.Lucas.prime_of_checks
