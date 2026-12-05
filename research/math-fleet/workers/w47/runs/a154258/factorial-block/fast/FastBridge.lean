module

public import LucasCheck
public import FastPower

public section
namespace A154258.Block.Lucas.Fast

theorem cast_squareAndMultiply (p a : Nat) (bs : List Bool) :
    (squareAndMultiply p a bs : ZMod p) = (a : ZMod p)^(decode bs) := by
  induction bs with
  | nil => simp [squareAndMultiply, decode]
  | cons b bs ih =>
    cases b <;> simp [squareAndMultiply, decode, ZMod.natCast_mod, two_mul, pow_add, ih]

theorem check_sound (p a e : Nat) (one : Bool) (h : check p a e one = true) :
    decide (remainder p a e = 1) = one := by
  let bs := bits 132 e
  have test : (decide (decode bs = e) && (decide (squareAndMultiply p a bs % p = 1) == one)) = true := h
  obtain ⟨hdecode, hvalue⟩ := Bool.and_eq_true_iff.mp test
  have de : decode bs = e := of_decide_eq_true hdecode
  have hv := congrArg ZMod.val (cast_squareAndMultiply p a bs)
  rw [de, ZMod.val_natCast, val_pow] at hv
  rw [← hv]
  exact (beq_iff_eq.mp hvalue)

theorem prime_of_fast_checks (p a : Nat) (P : List Nat) (hp : 1 < p)
    (hf : PrimeList P) (hprod : P.prod = p-1)
    (hone : check p a (p-1) true = true)
    (hproper : P.all (fun q => check p a ((p-1)/q) false) = true) : p.Prime := by
  apply prime_of_checks p a P hp hf hprod
  · exact of_decide_eq_true (check_sound _ _ _ _ hone)
  · apply List.all_eq_true.mpr
    intro q hq
    exact decide_eq_true (of_decide_eq_false (check_sound _ _ _ _ (List.all_eq_true.mp hproper q hq)))

end A154258.Block.Lucas.Fast

#print axioms A154258.Block.Lucas.Fast.prime_of_fast_checks
