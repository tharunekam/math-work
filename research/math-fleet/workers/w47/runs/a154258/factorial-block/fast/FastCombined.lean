module

public import LucasCheck
public import FastAll
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.NormNum.Prime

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


namespace A154258.Block.Lucas

theorem p2 : Nat.Prime 2 := by norm_num

theorem p3 : Nat.Prime 3 := by norm_num

theorem p5 : Nat.Prime 5 := by norm_num

theorem p7 : Nat.Prime 7 := by norm_num

theorem p11 : Nat.Prime 11 := by norm_num

theorem p13 : Nat.Prime 13 := by norm_num

theorem p17 : Nat.Prime 17 := by norm_num

theorem p19 : Nat.Prime 19 := by norm_num

theorem p23 : Nat.Prime 23 := by norm_num

theorem p29 : Nat.Prime 29 := by norm_num

theorem p31 : Nat.Prime 31 := by norm_num

theorem p37 : Nat.Prime 37 := by norm_num

theorem p41 : Nat.Prime 41 := by norm_num

theorem p43 : Nat.Prime 43 := by norm_num

theorem p47 : Nat.Prime 47 := by norm_num

theorem p53 : Nat.Prime 53 := by norm_num

theorem p59 : Nat.Prime 59 := by norm_num

theorem p61 : Nat.Prime 61 := by norm_num

theorem p67 : Nat.Prime 67 := by norm_num

theorem p71 : Nat.Prime 71 := by norm_num

theorem p73 : Nat.Prime 73 := by norm_num

theorem p83 : Nat.Prime 83 := by norm_num

theorem p89 : Nat.Prime 89 := by norm_num

theorem p97 : Nat.Prime 97 := by norm_num

theorem p103 : Nat.Prime 103 := by norm_num

theorem p107 : Nat.Prime 107 := by norm_num

theorem p113 : Nat.Prime 113 := by norm_num

theorem p137 : Nat.Prime 137 := by norm_num

theorem p139 : Nat.Prime 139 := by norm_num

theorem p151 : Nat.Prime 151 := by norm_num

theorem p167 : Nat.Prime 167 := by norm_num

theorem p173 : Nat.Prime 173 := by norm_num

theorem p179 : Nat.Prime 179 := by norm_num

theorem p181 : Nat.Prime 181 := by norm_num

theorem p191 : Nat.Prime 191 := by norm_num

theorem p193 : Nat.Prime 193 := by norm_num

theorem p197 : Nat.Prime 197 := by norm_num

theorem p199 : Nat.Prime 199 := by norm_num

theorem p229 : Nat.Prime 229 := by norm_num

theorem p233 : Nat.Prime 233 := by norm_num

theorem p239 : Nat.Prime 239 := by norm_num

theorem p241 : Nat.Prime 241 := by norm_num

theorem p269 : Nat.Prime 269 := by norm_num

theorem p271 : Nat.Prime 271 := by norm_num

theorem p277 : Nat.Prime 277 := by norm_num

theorem p281 : Nat.Prime 281 := by norm_num

theorem p311 : Nat.Prime 311 := by norm_num

theorem p313 : Nat.Prime 313 := by norm_num

theorem p317 : Nat.Prime 317 := by norm_num

theorem p353 : Nat.Prime 353 := by norm_num

theorem p379 : Nat.Prime 379 := by norm_num

theorem p397 : Nat.Prime 397 := by norm_num

theorem p401 : Nat.Prime 401 := by norm_num

theorem p431 : Nat.Prime 431 := by norm_num

theorem p443 : Nat.Prime 443 := by norm_num

theorem p461 : Nat.Prime 461 := by norm_num

theorem p463 : Nat.Prime 463 := by norm_num

theorem p467 : Nat.Prime 467 := by norm_num

theorem p479 : Nat.Prime 479 := by norm_num

theorem p523 : Nat.Prime 523 := by norm_num

theorem p547 : Nat.Prime 547 := by norm_num

theorem p557 : Nat.Prime 557 := by norm_num

theorem p571 : Nat.Prime 571 := by norm_num

theorem p577 : Nat.Prime 577 := by norm_num

theorem p601 : Nat.Prime 601 := by norm_num

theorem p613 : Nat.Prime 613 := by norm_num

theorem p619 : Nat.Prime 619 := by norm_num

theorem p641 : Nat.Prime 641 := by norm_num

theorem p643 : Nat.Prime 643 := by norm_num

theorem p677 : Nat.Prime 677 := by norm_num

theorem p701 : Nat.Prime 701 := by norm_num

theorem p733 : Nat.Prime 733 := by norm_num

theorem p743 : Nat.Prime 743 := by norm_num

theorem p757 : Nat.Prime 757 := by norm_num

theorem p769 : Nat.Prime 769 := by norm_num

theorem p773 : Nat.Prime 773 := by norm_num

theorem p809 : Nat.Prime 809 := by norm_num

theorem p811 : Nat.Prime 811 := by norm_num

theorem p821 : Nat.Prime 821 := by norm_num

theorem p827 : Nat.Prime 827 := by norm_num

theorem p857 : Nat.Prime 857 := by norm_num

theorem p877 : Nat.Prime 877 := by norm_num

theorem p883 : Nat.Prime 883 := by norm_num

theorem p911 : Nat.Prime 911 := by norm_num

theorem p947 : Nat.Prime 947 := by norm_num

theorem p953 : Nat.Prime 953 := by norm_num

theorem p983 : Nat.Prime 983 := by norm_num

theorem p991 : Nat.Prime 991 := by norm_num

theorem p1097 : Nat.Prime 1097 := by norm_num

theorem p1163 : Nat.Prime 1163 := by norm_num

theorem p1181 : Nat.Prime 1181 := by norm_num

theorem p1231 : Nat.Prime 1231 := by norm_num

theorem p1237 : Nat.Prime 1237 := by norm_num

theorem p1291 : Nat.Prime 1291 := by norm_num

theorem p1319 : Nat.Prime 1319 := by norm_num

theorem p1327 : Nat.Prime 1327 := by norm_num

theorem p1601 : Nat.Prime 1601 := by norm_num

theorem p1709 : Nat.Prime 1709 := by norm_num

theorem p1831 : Nat.Prime 1831 := by norm_num

theorem p1931 : Nat.Prime 1931 := by norm_num

theorem p1949 : Nat.Prime 1949 := by norm_num

theorem p2081 : Nat.Prime 2081 := by norm_num

theorem p2297 : Nat.Prime 2297 := by norm_num

theorem p2351 : Nat.Prime 2351 := by norm_num

theorem p2371 : Nat.Prime 2371 := by norm_num

theorem p2417 : Nat.Prime 2417 := by norm_num

theorem p2441 : Nat.Prime 2441 := by norm_num

theorem p2689 : Nat.Prime 2689 := by norm_num

theorem p2797 : Nat.Prime 2797 := by norm_num

theorem p2857 : Nat.Prime 2857 := by norm_num

theorem p3343 : Nat.Prime 3343 := by norm_num

theorem p3943 : Nat.Prime 3943 := by norm_num

theorem p4057 : Nat.Prime 4057 := by norm_num

theorem p4079 : Nat.Prime 4079 := by norm_num

theorem p4447 : Nat.Prime 4447 := by norm_num

theorem p4549 : Nat.Prime 4549 := by norm_num

theorem p4651 : Nat.Prime 4651 := by norm_num

theorem p5119 : Nat.Prime 5119 := by norm_num

theorem p5167 : Nat.Prime 5167 := by norm_num

theorem p5581 : Nat.Prime 5581 := by norm_num

theorem p5807 : Nat.Prime 5807 := by norm_num

theorem p5939 : Nat.Prime 5939 := by norm_num

theorem p6217 : Nat.Prime 6217 := by norm_num

theorem p6599 : Nat.Prime 6599 := by norm_num

theorem p7673 : Nat.Prime 7673 := by norm_num

theorem p7717 : Nat.Prime 7717 := by norm_num

theorem p7937 : Nat.Prime 7937 := by norm_num

theorem p8111 : Nat.Prime 8111 := by norm_num

theorem p8513 : Nat.Prime 8513 := by norm_num

theorem p8629 : Nat.Prime 8629 := by norm_num

theorem p9337 : Nat.Prime 9337 := by norm_num

theorem p12487 : Nat.Prime 12487 :=
  Fast.prime_of_fast_checks 12487 3 [2, 3, 2081] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p2081 PrimeList.nil))) (by decide) Fast.checks12487.1 Fast.checks12487.2

theorem p12553 : Nat.Prime 12553 :=
  Fast.prime_of_fast_checks 12553 5 [2, 2, 2, 3, 523] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p523 PrimeList.nil))))) (by decide) Fast.checks12553.1 Fast.checks12553.2

theorem p12781 : Nat.Prime 12781 :=
  Fast.prime_of_fast_checks 12781 2 [2, 2, 3, 3, 5, 71] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p71 PrimeList.nil)))))) (by decide) Fast.checks12781.1 Fast.checks12781.2

theorem p13339 : Nat.Prime 13339 :=
  Fast.prime_of_fast_checks 13339 2 [2, 3, 3, 3, 13, 19] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p13 (PrimeList.cons p19 PrimeList.nil)))))) (by decide) Fast.checks13339.1 Fast.checks13339.2

theorem p13873 : Nat.Prime 13873 :=
  Fast.prime_of_fast_checks 13873 5 [2, 2, 2, 2, 3, 17, 17] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p17 (PrimeList.cons p17 PrimeList.nil))))))) (by decide) Fast.checks13873.1 Fast.checks13873.2

theorem p14009 : Nat.Prime 14009 :=
  Fast.prime_of_fast_checks 14009 3 [2, 2, 2, 17, 103] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p17 (PrimeList.cons p103 PrimeList.nil))))) (by decide) Fast.checks14009.1 Fast.checks14009.2

theorem p14051 : Nat.Prime 14051 :=
  Fast.prime_of_fast_checks 14051 2 [2, 5, 5, 281] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p281 PrimeList.nil)))) (by decide) Fast.checks14051.1 Fast.checks14051.2

theorem p15233 : Nat.Prime 15233 :=
  Fast.prime_of_fast_checks 15233 3 [2, 2, 2, 2, 2, 2, 2, 7, 17] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p7 (PrimeList.cons p17 PrimeList.nil))))))))) (by decide) Fast.checks15233.1 Fast.checks15233.2

theorem p16427 : Nat.Prime 16427 :=
  Fast.prime_of_fast_checks 16427 2 [2, 43, 191] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p43 (PrimeList.cons p191 PrimeList.nil))) (by decide) Fast.checks16427.1 Fast.checks16427.2

theorem p16921 : Nat.Prime 16921 :=
  Fast.prime_of_fast_checks 16921 17 [2, 2, 2, 3, 3, 5, 47] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p47 PrimeList.nil))))))) (by decide) Fast.checks16921.1 Fast.checks16921.2

theorem p17027 : Nat.Prime 17027 :=
  Fast.prime_of_fast_checks 17027 2 [2, 8513] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p8513 PrimeList.nil)) (by decide) Fast.checks17027.1 Fast.checks17027.2

theorem p17747 : Nat.Prime 17747 :=
  Fast.prime_of_fast_checks 17747 2 [2, 19, 467] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p19 (PrimeList.cons p467 PrimeList.nil))) (by decide) Fast.checks17747.1 Fast.checks17747.2

theorem p17749 : Nat.Prime 17749 :=
  Fast.prime_of_fast_checks 17749 2 [2, 2, 3, 3, 17, 29] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p17 (PrimeList.cons p29 PrimeList.nil)))))) (by decide) Fast.checks17749.1 Fast.checks17749.2

theorem p17839 : Nat.Prime 17839 :=
  Fast.prime_of_fast_checks 17839 6 [2, 3, 3, 991] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p991 PrimeList.nil)))) (by decide) Fast.checks17839.1 Fast.checks17839.2

theorem p18311 : Nat.Prime 18311 :=
  Fast.prime_of_fast_checks 18311 13 [2, 5, 1831] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p1831 PrimeList.nil))) (by decide) Fast.checks18311.1 Fast.checks18311.2

theorem p19709 : Nat.Prime 19709 :=
  Fast.prime_of_fast_checks 19709 2 [2, 2, 13, 379] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p13 (PrimeList.cons p379 PrimeList.nil)))) (by decide) Fast.checks19709.1 Fast.checks19709.2

theorem p20509 : Nat.Prime 20509 :=
  Fast.prime_of_fast_checks 20509 2 [2, 2, 3, 1709] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p1709 PrimeList.nil)))) (by decide) Fast.checks20509.1 Fast.checks20509.2

theorem p25117 : Nat.Prime 25117 :=
  Fast.prime_of_fast_checks 25117 5 [2, 2, 3, 7, 13, 23] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p13 (PrimeList.cons p23 PrimeList.nil)))))) (by decide) Fast.checks25117.1 Fast.checks25117.2

theorem p25169 : Nat.Prime 25169 :=
  Fast.prime_of_fast_checks 25169 3 [2, 2, 2, 2, 11, 11, 13] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p11 (PrimeList.cons p11 (PrimeList.cons p13 PrimeList.nil))))))) (by decide) Fast.checks25169.1 Fast.checks25169.2

theorem p30071 : Nat.Prime 30071 :=
  Fast.prime_of_fast_checks 30071 13 [2, 5, 31, 97] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p31 (PrimeList.cons p97 PrimeList.nil)))) (by decide) Fast.checks30071.1 Fast.checks30071.2

theorem p30467 : Nat.Prime 30467 :=
  Fast.prime_of_fast_checks 30467 2 [2, 15233] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p15233 PrimeList.nil)) (by decide) Fast.checks30467.1 Fast.checks30467.2

theorem p31159 : Nat.Prime 31159 :=
  Fast.prime_of_fast_checks 31159 3 [2, 3, 3, 3, 577] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p577 PrimeList.nil))))) (by decide) Fast.checks31159.1 Fast.checks31159.2

theorem p32191 : Nat.Prime 32191 :=
  Fast.prime_of_fast_checks 32191 6 [2, 3, 5, 29, 37] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p29 (PrimeList.cons p37 PrimeList.nil))))) (by decide) Fast.checks32191.1 Fast.checks32191.2

theorem p32633 : Nat.Prime 32633 :=
  Fast.prime_of_fast_checks 32633 3 [2, 2, 2, 4079] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p4079 PrimeList.nil)))) (by decide) Fast.checks32633.1 Fast.checks32633.2

theorem p34721 : Nat.Prime 34721 :=
  Fast.prime_of_fast_checks 34721 3 [2, 2, 2, 2, 2, 5, 7, 31] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p7 (PrimeList.cons p31 PrimeList.nil)))))))) (by decide) Fast.checks34721.1 Fast.checks34721.2

theorem p38651 : Nat.Prime 38651 :=
  Fast.prime_of_fast_checks 38651 2 [2, 5, 5, 773] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p773 PrimeList.nil)))) (by decide) Fast.checks38651.1 Fast.checks38651.2

theorem p43093 : Nat.Prime 43093 :=
  Fast.prime_of_fast_checks 43093 5 [2, 2, 3, 3, 3, 3, 7, 19] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p19 PrimeList.nil)))))))) (by decide) Fast.checks43093.1 Fast.checks43093.2

theorem p43189 : Nat.Prime 43189 :=
  Fast.prime_of_fast_checks 43189 2 [2, 2, 3, 59, 61] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p59 (PrimeList.cons p61 PrimeList.nil))))) (by decide) Fast.checks43189.1 Fast.checks43189.2

theorem p46957 : Nat.Prime 46957 :=
  Fast.prime_of_fast_checks 46957 5 [2, 2, 3, 7, 13, 43] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p13 (PrimeList.cons p43 PrimeList.nil)))))) (by decide) Fast.checks46957.1 Fast.checks46957.2

theorem p47317 : Nat.Prime 47317 :=
  Fast.prime_of_fast_checks 47317 6 [2, 2, 3, 3943] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3943 PrimeList.nil)))) (by decide) Fast.checks47317.1 Fast.checks47317.2

theorem p47623 : Nat.Prime 47623 :=
  Fast.prime_of_fast_checks 47623 3 [2, 3, 7937] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p7937 PrimeList.nil))) (by decide) Fast.checks47623.1 Fast.checks47623.2

theorem p48731 : Nat.Prime 48731 :=
  Fast.prime_of_fast_checks 48731 6 [2, 5, 11, 443] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p11 (PrimeList.cons p443 PrimeList.nil)))) (by decide) Fast.checks48731.1 Fast.checks48731.2

theorem p48857 : Nat.Prime 48857 :=
  Fast.prime_of_fast_checks 48857 3 [2, 2, 2, 31, 197] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p31 (PrimeList.cons p197 PrimeList.nil))))) (by decide) Fast.checks48857.1 Fast.checks48857.2

theorem p50753 : Nat.Prime 50753 :=
  Fast.prime_of_fast_checks 50753 3 [2, 2, 2, 2, 2, 2, 13, 61] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p13 (PrimeList.cons p61 PrimeList.nil)))))))) (by decide) Fast.checks50753.1 Fast.checks50753.2

theorem p51427 : Nat.Prime 51427 :=
  Fast.prime_of_fast_checks 51427 2 [2, 3, 3, 2857] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p2857 PrimeList.nil)))) (by decide) Fast.checks51427.1 Fast.checks51427.2

theorem p66973 : Nat.Prime 66973 :=
  Fast.prime_of_fast_checks 66973 2 [2, 2, 3, 5581] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5581 PrimeList.nil)))) (by decide) Fast.checks66973.1 Fast.checks66973.2

theorem p72101 : Nat.Prime 72101 :=
  Fast.prime_of_fast_checks 72101 2 [2, 2, 5, 5, 7, 103] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p7 (PrimeList.cons p103 PrimeList.nil)))))) (by decide) Fast.checks72101.1 Fast.checks72101.2

theorem p74923 : Nat.Prime 74923 :=
  Fast.prime_of_fast_checks 74923 5 [2, 3, 12487] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p12487 PrimeList.nil))) (by decide) Fast.checks74923.1 Fast.checks74923.2

theorem p99131 : Nat.Prime 99131 :=
  Fast.prime_of_fast_checks 99131 6 [2, 5, 23, 431] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p23 (PrimeList.cons p431 PrimeList.nil)))) (by decide) Fast.checks99131.1 Fast.checks99131.2

theorem p100829 : Nat.Prime 100829 :=
  Fast.prime_of_fast_checks 100829 2 [2, 2, 7, 13, 277] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p7 (PrimeList.cons p13 (PrimeList.cons p277 PrimeList.nil))))) (by decide) Fast.checks100829.1 Fast.checks100829.2

theorem p104639 : Nat.Prime 104639 :=
  Fast.prime_of_fast_checks 104639 13 [2, 113, 463] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p113 (PrimeList.cons p463 PrimeList.nil))) (by decide) Fast.checks104639.1 Fast.checks104639.2

theorem p128551 : Nat.Prime 128551 :=
  Fast.prime_of_fast_checks 128551 11 [2, 3, 5, 5, 857] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p857 PrimeList.nil))))) (by decide) Fast.checks128551.1 Fast.checks128551.2

theorem p132701 : Nat.Prime 132701 :=
  Fast.prime_of_fast_checks 132701 2 [2, 2, 5, 5, 1327] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p1327 PrimeList.nil))))) (by decide) Fast.checks132701.1 Fast.checks132701.2

theorem p134257 : Nat.Prime 134257 :=
  Fast.prime_of_fast_checks 134257 5 [2, 2, 2, 2, 3, 2797] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p2797 PrimeList.nil)))))) (by decide) Fast.checks134257.1 Fast.checks134257.2

theorem p140263 : Nat.Prime 140263 :=
  Fast.prime_of_fast_checks 140263 3 [2, 3, 97, 241] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p97 (PrimeList.cons p241 PrimeList.nil)))) (by decide) Fast.checks140263.1 Fast.checks140263.2

theorem p176777 : Nat.Prime 176777 :=
  Fast.prime_of_fast_checks 176777 3 [2, 2, 2, 19, 1163] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p19 (PrimeList.cons p1163 PrimeList.nil))))) (by decide) Fast.checks176777.1 Fast.checks176777.2

theorem p182821 : Nat.Prime 182821 :=
  Fast.prime_of_fast_checks 182821 6 [2, 2, 3, 5, 11, 277] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p11 (PrimeList.cons p277 PrimeList.nil)))))) (by decide) Fast.checks182821.1 Fast.checks182821.2

theorem p192949 : Nat.Prime 192949 :=
  Fast.prime_of_fast_checks 192949 2 [2, 2, 3, 7, 2297] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p2297 PrimeList.nil))))) (by decide) Fast.checks192949.1 Fast.checks192949.2

theorem p240139 : Nat.Prime 240139 :=
  Fast.prime_of_fast_checks 240139 2 [2, 3, 3, 3, 4447] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p4447 PrimeList.nil))))) (by decide) Fast.checks240139.1 Fast.checks240139.2

theorem p261323 : Nat.Prime 261323 :=
  Fast.prime_of_fast_checks 261323 2 [2, 193, 677] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p193 (PrimeList.cons p677 PrimeList.nil))) (by decide) Fast.checks261323.1 Fast.checks261323.2

theorem p265403 : Nat.Prime 265403 :=
  Fast.prime_of_fast_checks 265403 2 [2, 132701] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p132701 PrimeList.nil)) (by decide) Fast.checks265403.1 Fast.checks265403.2

theorem p321911 : Nat.Prime 321911 :=
  Fast.prime_of_fast_checks 321911 13 [2, 5, 32191] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p32191 PrimeList.nil))) (by decide) Fast.checks321911.1 Fast.checks321911.2

theorem p360853 : Nat.Prime 360853 :=
  Fast.prime_of_fast_checks 360853 2 [2, 2, 3, 30071] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p30071 PrimeList.nil)))) (by decide) Fast.checks360853.1 Fast.checks360853.2

theorem p386501 : Nat.Prime 386501 :=
  Fast.prime_of_fast_checks 386501 3 [2, 2, 5, 5, 5, 773] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p773 PrimeList.nil)))))) (by decide) Fast.checks386501.1 Fast.checks386501.2

theorem p479569 : Nat.Prime 479569 :=
  Fast.prime_of_fast_checks 479569 7 [2, 2, 2, 2, 3, 97, 103] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p97 (PrimeList.cons p103 PrimeList.nil))))))) (by decide) Fast.checks479569.1 Fast.checks479569.2

theorem p514271 : Nat.Prime 514271 :=
  Fast.prime_of_fast_checks 514271 7 [2, 5, 51427] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p51427 PrimeList.nil))) (by decide) Fast.checks514271.1 Fast.checks514271.2

theorem p530807 : Nat.Prime 530807 :=
  Fast.prime_of_fast_checks 530807 5 [2, 265403] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p265403 PrimeList.nil)) (by decide) Fast.checks530807.1 Fast.checks530807.2

theorem p568133 : Nat.Prime 568133 :=
  Fast.prime_of_fast_checks 568133 2 [2, 2, 173, 821] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p173 (PrimeList.cons p821 PrimeList.nil)))) (by decide) Fast.checks568133.1 Fast.checks568133.2

theorem p702869 : Nat.Prime 702869 :=
  Fast.prime_of_fast_checks 702869 2 [2, 2, 199, 883] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p199 (PrimeList.cons p883 PrimeList.nil)))) (by decide) Fast.checks702869.1 Fast.checks702869.2

theorem p712681 : Nat.Prime 712681 :=
  Fast.prime_of_fast_checks 712681 13 [2, 2, 2, 3, 5, 5939] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p5939 PrimeList.nil)))))) (by decide) Fast.checks712681.1 Fast.checks712681.2

theorem p816271 : Nat.Prime 816271 :=
  Fast.prime_of_fast_checks 816271 6 [2, 3, 5, 7, 13, 13, 23] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p7 (PrimeList.cons p13 (PrimeList.cons p13 (PrimeList.cons p23 PrimeList.nil))))))) (by decide) Fast.checks816271.1 Fast.checks816271.2

theorem p851351 : Nat.Prime 851351 :=
  Fast.prime_of_fast_checks 851351 7 [2, 5, 5, 17027] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p17027 PrimeList.nil)))) (by decide) Fast.checks851351.1 Fast.checks851351.2

theorem p868867 : Nat.Prime 868867 :=
  Fast.prime_of_fast_checks 868867 5 [2, 3, 179, 809] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p179 (PrimeList.cons p809 PrimeList.nil)))) (by decide) Fast.checks868867.1 Fast.checks868867.2

theorem p958339 : Nat.Prime 958339 :=
  Fast.prime_of_fast_checks 958339 2 [2, 3, 3, 3, 17747] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p17747 PrimeList.nil))))) (by decide) Fast.checks958339.1 Fast.checks958339.2

theorem p1029521 : Nat.Prime 1029521 :=
  Fast.prime_of_fast_checks 1029521 3 [2, 2, 2, 2, 5, 17, 757] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p17 (PrimeList.cons p757 PrimeList.nil))))))) (by decide) Fast.checks1029521.1 Fast.checks1029521.2

theorem p1085407 : Nat.Prime 1085407 :=
  Fast.prime_of_fast_checks 1085407 3 [2, 3, 7, 43, 601] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p43 (PrimeList.cons p601 PrimeList.nil))))) (by decide) Fast.checks1085407.1 Fast.checks1085407.2

theorem p1208387 : Nat.Prime 1208387 :=
  Fast.prime_of_fast_checks 1208387 2 [2, 43, 14051] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p43 (PrimeList.cons p14051 PrimeList.nil))) (by decide) Fast.checks1208387.1 Fast.checks1208387.2

theorem p1273543 : Nat.Prime 1273543 :=
  Fast.prime_of_fast_checks 1273543 3 [2, 3, 31, 41, 167] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p31 (PrimeList.cons p41 (PrimeList.cons p167 PrimeList.nil))))) (by decide) Fast.checks1273543.1 Fast.checks1273543.2

theorem p1301347 : Nat.Prime 1301347 :=
  Fast.prime_of_fast_checks 1301347 11 [2, 3, 3, 3, 3, 29, 277] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p29 (PrimeList.cons p277 PrimeList.nil))))))) (by decide) Fast.checks1301347.1 Fast.checks1301347.2

theorem p1610347 : Nat.Prime 1610347 :=
  Fast.prime_of_fast_checks 1610347 2 [2, 3, 59, 4549] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p59 (PrimeList.cons p4549 PrimeList.nil)))) (by decide) Fast.checks1610347.1 Fast.checks1610347.2

theorem p1736051 : Nat.Prime 1736051 :=
  Fast.prime_of_fast_checks 1736051 2 [2, 5, 5, 34721] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p34721 PrimeList.nil)))) (by decide) Fast.checks1736051.1 Fast.checks1736051.2

theorem p1812091 : Nat.Prime 1812091 :=
  Fast.prime_of_fast_checks 1812091 3 [2, 3, 5, 7, 8629] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p7 (PrimeList.cons p8629 PrimeList.nil))))) (by decide) Fast.checks1812091.1 Fast.checks1812091.2

theorem p2715997 : Nat.Prime 2715997 :=
  Fast.prime_of_fast_checks 2715997 5 [2, 2, 3, 239, 947] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p239 (PrimeList.cons p947 PrimeList.nil))))) (by decide) Fast.checks2715997.1 Fast.checks2715997.2

theorem p2720897 : Nat.Prime 2720897 :=
  Fast.prime_of_fast_checks 2720897 3 [2, 2, 2, 2, 2, 2, 2, 29, 733] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p29 (PrimeList.cons p733 PrimeList.nil))))))))) (by decide) Fast.checks2720897.1 Fast.checks2720897.2

theorem p2901097 : Nat.Prime 2901097 :=
  Fast.prime_of_fast_checks 2901097 10 [2, 2, 2, 3, 3, 3, 3, 11, 11, 37] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p11 (PrimeList.cons p11 (PrimeList.cons p37 PrimeList.nil)))))))))) (by decide) Fast.checks2901097.1 Fast.checks2901097.2

theorem p3135877 : Nat.Prime 3135877 :=
  Fast.prime_of_fast_checks 3135877 5 [2, 2, 3, 261323] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p261323 PrimeList.nil)))) (by decide) Fast.checks3135877.1 Fast.checks3135877.2

theorem p3137593 : Nat.Prime 3137593 :=
  Fast.prime_of_fast_checks 3137593 5 [2, 2, 2, 3, 239, 547] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p239 (PrimeList.cons p547 PrimeList.nil)))))) (by decide) Fast.checks3137593.1 Fast.checks3137593.2

theorem p3515713 : Nat.Prime 3515713 :=
  Fast.prime_of_fast_checks 3515713 5 [2, 2, 2, 2, 2, 2, 3, 18311] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p18311 PrimeList.nil)))))))) (by decide) Fast.checks3515713.1 Fast.checks3515713.2

theorem p4022063 : Nat.Prime 4022063 :=
  Fast.prime_of_fast_checks 4022063 5 [2, 11, 182821] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p11 (PrimeList.cons p182821 PrimeList.nil))) (by decide) Fast.checks4022063.1 Fast.checks4022063.2

theorem p4669277 : Nat.Prime 4669277 :=
  Fast.prime_of_fast_checks 4669277 2 [2, 2, 23, 50753] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p23 (PrimeList.cons p50753 PrimeList.nil)))) (by decide) Fast.checks4669277.1 Fast.checks4669277.2

theorem p7250323 : Nat.Prime 7250323 :=
  Fast.prime_of_fast_checks 7250323 2 [2, 3, 1208387] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p1208387 PrimeList.nil))) (by decide) Fast.checks7250323.1 Fast.checks7250323.2

theorem p7496519 : Nat.Prime 7496519 :=
  Fast.prime_of_fast_checks 7496519 7 [2, 281, 13339] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p281 (PrimeList.cons p13339 PrimeList.nil))) (by decide) Fast.checks7496519.1 Fast.checks7496519.2

theorem p11418857 : Nat.Prime 11418857 :=
  Fast.prime_of_fast_checks 11418857 3 [2, 2, 2, 23, 229, 271] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p23 (PrimeList.cons p229 (PrimeList.cons p271 PrimeList.nil)))))) (by decide) Fast.checks11418857.1 Fast.checks11418857.2

theorem p16366183 : Nat.Prime 16366183 :=
  Fast.prime_of_fast_checks 16366183 3 [2, 3, 7, 19, 20509] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p19 (PrimeList.cons p20509 PrimeList.nil))))) (by decide) Fast.checks16366183.1 Fast.checks16366183.2

theorem p18126533 : Nat.Prime 18126533 :=
  Fast.prime_of_fast_checks 18126533 2 [2, 2, 19, 19, 12553] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p19 (PrimeList.cons p19 (PrimeList.cons p12553 PrimeList.nil))))) (by decide) Fast.checks18126533.1 Fast.checks18126533.2

theorem p21881029 : Nat.Prime 21881029 :=
  Fast.prime_of_fast_checks 21881029 2 [2, 2, 3, 13, 140263] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p13 (PrimeList.cons p140263 PrimeList.nil))))) (by decide) Fast.checks21881029.1 Fast.checks21881029.2

theorem p27081709 : Nat.Prime 27081709 :=
  Fast.prime_of_fast_checks 27081709 10 [2, 2, 3, 29, 59, 1319] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p29 (PrimeList.cons p59 (PrimeList.cons p1319 PrimeList.nil)))))) (by decide) Fast.checks27081709.1 Fast.checks27081709.2

theorem p27159959 : Nat.Prime 27159959 :=
  Fast.prime_of_fast_checks 27159959 7 [2, 7, 41, 47317] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p7 (PrimeList.cons p41 (PrimeList.cons p47317 PrimeList.nil)))) (by decide) Fast.checks27159959.1 Fast.checks27159959.2

theorem p31436219 : Nat.Prime 31436219 :=
  Fast.prime_of_fast_checks 31436219 2 [2, 11, 103, 13873] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p11 (PrimeList.cons p103 (PrimeList.cons p13873 PrimeList.nil)))) (by decide) Fast.checks31436219.1 Fast.checks31436219.2

theorem p37515437 : Nat.Prime 37515437 :=
  Fast.prime_of_fast_checks 37515437 2 [2, 2, 7, 43, 31159] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p7 (PrimeList.cons p43 (PrimeList.cons p31159 PrimeList.nil))))) (by decide) Fast.checks37515437.1 Fast.checks37515437.2

theorem p40910801 : Nat.Prime 40910801 :=
  Fast.prime_of_fast_checks 40910801 3 [2, 2, 2, 2, 5, 5, 7, 19, 769] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p7 (PrimeList.cons p19 (PrimeList.cons p769 PrimeList.nil))))))))) (by decide) Fast.checks40910801.1 Fast.checks40910801.2

theorem p54319919 : Nat.Prime 54319919 :=
  Fast.prime_of_fast_checks 54319919 11 [2, 27159959] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p27159959 PrimeList.nil)) (by decide) Fast.checks54319919.1 Fast.checks54319919.2

theorem p65301529 : Nat.Prime 65301529 :=
  Fast.prime_of_fast_checks 65301529 7 [2, 2, 2, 3, 2720897] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p2720897 PrimeList.nil))))) (by decide) Fast.checks65301529.1 Fast.checks65301529.2

theorem p82178851 : Nat.Prime 82178851 :=
  Fast.prime_of_fast_checks 82178851 2 [2, 3, 5, 5, 13, 17, 37, 67] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p13 (PrimeList.cons p17 (PrimeList.cons p37 (PrimeList.cons p67 PrimeList.nil)))))))) (by decide) Fast.checks82178851.1 Fast.checks82178851.2

theorem p122386373 : Nat.Prime 122386373 :=
  Fast.prime_of_fast_checks 122386373 2 [2, 2, 19, 1610347] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p19 (PrimeList.cons p1610347 PrimeList.nil)))) (by decide) Fast.checks122386373.1 Fast.checks122386373.2

theorem p122920729 : Nat.Prime 122920729 :=
  Fast.prime_of_fast_checks 122920729 33 [2, 2, 2, 3, 7, 19, 97, 397] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p19 (PrimeList.cons p97 (PrimeList.cons p397 PrimeList.nil)))))))) (by decide) Fast.checks122920729.1 Fast.checks122920729.2

theorem p132650233 : Nat.Prime 132650233 :=
  Fast.prime_of_fast_checks 132650233 15 [2, 2, 2, 3, 11, 13, 38651] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p11 (PrimeList.cons p13 (PrimeList.cons p38651 PrimeList.nil))))))) (by decide) Fast.checks132650233.1 Fast.checks132650233.2

theorem p136761283 : Nat.Prime 136761283 :=
  Fast.prime_of_fast_checks 136761283 2 [2, 3, 3, 7, 1085407] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p1085407 PrimeList.nil))))) (by decide) Fast.checks136761283.1 Fast.checks136761283.2

theorem p300123497 : Nat.Prime 300123497 :=
  Fast.prime_of_fast_checks 300123497 3 [2, 2, 2, 37515437] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p37515437 PrimeList.nil)))) (by decide) Fast.checks300123497.1 Fast.checks300123497.2

theorem p307928087 : Nat.Prime 307928087 :=
  Fast.prime_of_fast_checks 307928087 5 [2, 271, 568133] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p271 (PrimeList.cons p568133 PrimeList.nil))) (by decide) Fast.checks307928087.1 Fast.checks307928087.2

theorem p409708037 : Nat.Prime 409708037 :=
  Fast.prime_of_fast_checks 409708037 2 [2, 2, 59, 1736051] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p59 (PrimeList.cons p1736051 PrimeList.nil)))) (by decide) Fast.checks409708037.1 Fast.checks409708037.2

theorem p421425689 : Nat.Prime 421425689 :=
  Fast.prime_of_fast_checks 421425689 3 [2, 2, 2, 23, 47, 48731] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p23 (PrimeList.cons p47 (PrimeList.cons p48731 PrimeList.nil)))))) (by decide) Fast.checks421425689.1 Fast.checks421425689.2

theorem p490985491 : Nat.Prime 490985491 :=
  Fast.prime_of_fast_checks 490985491 2 [2, 3, 5, 16366183] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p16366183 PrimeList.nil)))) (by decide) Fast.checks490985491.1 Fast.checks490985491.2

theorem p888944113 : Nat.Prime 888944113 :=
  Fast.prime_of_fast_checks 888944113 5 [2, 2, 2, 2, 3, 3, 3, 7, 23, 12781] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p23 (PrimeList.cons p12781 PrimeList.nil)))))))))) (by decide) Fast.checks888944113.1 Fast.checks888944113.2

theorem p1439122891 : Nat.Prime 1439122891 :=
  Fast.prime_of_fast_checks 1439122891 10 [2, 3, 5, 19, 19, 83, 1601] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p19 (PrimeList.cons p19 (PrimeList.cons p83 (PrimeList.cons p1601 PrimeList.nil))))))) (by decide) Fast.checks1439122891.1 Fast.checks1439122891.2

theorem p1769602453 : Nat.Prime 1769602453 :=
  Fast.prime_of_fast_checks 1769602453 2 [2, 2, 3, 47, 3137593] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p47 (PrimeList.cons p3137593 PrimeList.nil))))) (by decide) Fast.checks1769602453.1 Fast.checks1769602453.2

theorem p2700817927 : Nat.Prime 2700817927 :=
  Fast.prime_of_fast_checks 2700817927 3 [2, 3, 181, 613, 4057] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p181 (PrimeList.cons p613 (PrimeList.cons p4057 PrimeList.nil))))) (by decide) Fast.checks2700817927.1 Fast.checks2700817927.2

theorem p2880973649 : Nat.Prime 2880973649 :=
  Fast.prime_of_fast_checks 2880973649 3 [2, 2, 2, 2, 7, 19, 571, 2371] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p7 (PrimeList.cons p19 (PrimeList.cons p571 (PrimeList.cons p2371 PrimeList.nil)))))))) (by decide) Fast.checks2880973649.1 Fast.checks2880973649.2

theorem p11123707321 : Nat.Prime 11123707321 :=
  Fast.prime_of_fast_checks 11123707321 7 [2, 2, 2, 3, 3, 3, 3, 5, 11, 19, 16427] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p11 (PrimeList.cons p19 (PrimeList.cons p16427 PrimeList.nil))))))))))) (by decide) Fast.checks11123707321.1 Fast.checks11123707321.2

theorem p13148616161 : Nat.Prime 13148616161 :=
  Fast.prime_of_fast_checks 13148616161 3 [2, 2, 2, 2, 2, 5, 82178851] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p82178851 PrimeList.nil))))))) (by decide) Fast.checks13148616161.1 Fast.checks13148616161.2

theorem p17981517269 : Nat.Prime 17981517269 :=
  Fast.prime_of_fast_checks 17981517269 2 [2, 2, 11, 13, 31436219] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p11 (PrimeList.cons p13 (PrimeList.cons p31436219 PrimeList.nil))))) (by decide) Fast.checks17981517269.1 Fast.checks17981517269.2

theorem p40767429337 : Nat.Prime 40767429337 :=
  Fast.prime_of_fast_checks 40767429337 5 [2, 2, 2, 3, 43, 5119, 7717] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p43 (PrimeList.cons p5119 (PrimeList.cons p7717 PrimeList.nil))))))) (by decide) Fast.checks40767429337.1 Fast.checks40767429337.2

theorem p47389660613 : Nat.Prime 47389660613 :=
  Fast.prime_of_fast_checks 47389660613 2 [2, 2, 7, 29, 151, 386501] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p7 (PrimeList.cons p29 (PrimeList.cons p151 (PrimeList.cons p386501 PrimeList.nil)))))) (by decide) Fast.checks47389660613.1 Fast.checks47389660613.2

theorem p53398649081 : Nat.Prime 53398649081 :=
  Fast.prime_of_fast_checks 53398649081 6 [2, 2, 2, 5, 7, 199, 958339] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p7 (PrimeList.cons p199 (PrimeList.cons p958339 PrimeList.nil))))))) (by decide) Fast.checks53398649081.1 Fast.checks53398649081.2

theorem p61362672067 : Nat.Prime 61362672067 :=
  Fast.prime_of_fast_checks 61362672067 2 [2, 3, 3, 3, 83, 317, 43189] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p83 (PrimeList.cons p317 (PrimeList.cons p43189 PrimeList.nil))))))) (by decide) Fast.checks61362672067.1 Fast.checks61362672067.2

theorem p82787922589 : Nat.Prime 82787922589 :=
  Fast.prime_of_fast_checks 82787922589 2 [2, 2, 3, 7, 31, 151, 311, 677] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p31 (PrimeList.cons p151 (PrimeList.cons p311 (PrimeList.cons p677 PrimeList.nil)))))))) (by decide) Fast.checks82787922589.1 Fast.checks82787922589.2

theorem p94779321227 : Nat.Prime 94779321227 :=
  Fast.prime_of_fast_checks 94779321227 2 [2, 47389660613] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p47389660613 PrimeList.nil)) (by decide) Fast.checks94779321227.1 Fast.checks94779321227.2

theorem p101305761269 : Nat.Prime 101305761269 :=
  Fast.prime_of_fast_checks 101305761269 2 [2, 2, 19, 23, 71, 816271] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p19 (PrimeList.cons p23 (PrimeList.cons p71 (PrimeList.cons p816271 PrimeList.nil)))))) (by decide) Fast.checks101305761269.1 Fast.checks101305761269.2

theorem p106797298163 : Nat.Prime 106797298163 :=
  Fast.prime_of_fast_checks 106797298163 2 [2, 53398649081] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p53398649081 PrimeList.nil)) (by decide) Fast.checks106797298163.1 Fast.checks106797298163.2

theorem p136951432729 : Nat.Prime 136951432729 :=
  Fast.prime_of_fast_checks 136951432729 13 [2, 2, 2, 3, 11, 191, 2715997] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p11 (PrimeList.cons p191 (PrimeList.cons p2715997 PrimeList.nil))))))) (by decide) Fast.checks136951432729.1 Fast.checks136951432729.2

theorem p186141479989 : Nat.Prime 186141479989 :=
  Fast.prime_of_fast_checks 186141479989 2 [2, 2, 3, 53, 2797, 104639] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p53 (PrimeList.cons p2797 (PrimeList.cons p104639 PrimeList.nil)))))) (by decide) Fast.checks186141479989.1 Fast.checks186141479989.2

theorem p205379410097 : Nat.Prime 205379410097 :=
  Fast.prime_of_fast_checks 205379410097 5 [2, 2, 2, 2, 7, 29, 877, 72101] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p7 (PrimeList.cons p29 (PrimeList.cons p877 (PrimeList.cons p72101 PrimeList.nil)))))))) (by decide) Fast.checks205379410097.1 Fast.checks205379410097.2

theorem p547805730917 : Nat.Prime 547805730917 :=
  Fast.prime_of_fast_checks 547805730917 2 [2, 2, 136951432729] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p136951432729 PrimeList.nil))) (by decide) Fast.checks547805730917.1 Fast.checks547805730917.2

theorem p585710702347 : Nat.Prime 585710702347 :=
  Fast.prime_of_fast_checks 585710702347 3 [2, 3, 7, 11, 16921, 74923] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p11 (PrimeList.cons p16921 (PrimeList.cons p74923 PrimeList.nil)))))) (by decide) Fast.checks585710702347.1 Fast.checks585710702347.2

theorem p827879225891 : Nat.Prime 827879225891 :=
  Fast.prime_of_fast_checks 827879225891 2 [2, 5, 82787922589] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p82787922589 PrimeList.nil))) (by decide) Fast.checks827879225891.1 Fast.checks827879225891.2

theorem p880761632363 : Nat.Prime 880761632363 :=
  Fast.prime_of_fast_checks 880761632363 2 [2, 17, 134257, 192949] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p17 (PrimeList.cons p134257 (PrimeList.cons p192949 PrimeList.nil)))) (by decide) Fast.checks880761632363.1 Fast.checks880761632363.2

theorem p1419221167307 : Nat.Prime 1419221167307 :=
  Fast.prime_of_fast_checks 1419221167307 2 [2, 401, 1769602453] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p401 (PrimeList.cons p1769602453 PrimeList.nil))) (by decide) Fast.checks1419221167307.1 Fast.checks1419221167307.2

theorem p1761523264727 : Nat.Prime 1761523264727 :=
  Fast.prime_of_fast_checks 1761523264727 5 [2, 880761632363] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p880761632363 PrimeList.nil)) (by decide) Fast.checks1761523264727.1 Fast.checks1761523264727.2

theorem p2593435927217 : Nat.Prime 2593435927217 :=
  Fast.prime_of_fast_checks 2593435927217 3 [2, 2, 2, 2, 23, 8111, 868867] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p23 (PrimeList.cons p8111 (PrimeList.cons p868867 PrimeList.nil))))))) (by decide) Fast.checks2593435927217.1 Fast.checks2593435927217.2

theorem p2776729752239 : Nat.Prime 2776729752239 :=
  Fast.prime_of_fast_checks 2776729752239 7 [2, 13, 106797298163] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p13 (PrimeList.cons p106797298163 PrimeList.nil))) (by decide) Fast.checks2776729752239.1 Fast.checks2776729752239.2

theorem p4367526643091 : Nat.Prime 4367526643091 :=
  Fast.prime_of_fast_checks 4367526643091 2 [2, 5, 13, 32633, 1029521] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p13 (PrimeList.cons p32633 (PrimeList.cons p1029521 PrimeList.nil))))) (by decide) Fast.checks4367526643091.1 Fast.checks4367526643091.2

theorem p5166072647191 : Nat.Prime 5166072647191 :=
  Fast.prime_of_fast_checks 5166072647191 3 [2, 3, 3, 3, 5, 7, 13, 29, 7250323] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p7 (PrimeList.cons p13 (PrimeList.cons p29 (PrimeList.cons p7250323 PrimeList.nil))))))))) (by decide) Fast.checks5166072647191.1 Fast.checks5166072647191.2

theorem p10037836235359 : Nat.Prime 10037836235359 :=
  Fast.prime_of_fast_checks 10037836235359 3 [2, 3, 3, 19, 67, 151, 2901097] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p19 (PrimeList.cons p67 (PrimeList.cons p151 (PrimeList.cons p2901097 PrimeList.nil))))))) (by decide) Fast.checks10037836235359.1 Fast.checks10037836235359.2

theorem p10945587820081 : Nat.Prime 10945587820081 :=
  Fast.prime_of_fast_checks 10945587820081 11 [2, 2, 2, 2, 3, 5, 37, 233, 911, 5807] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p37 (PrimeList.cons p233 (PrimeList.cons p911 (PrimeList.cons p5807 PrimeList.nil)))))))))) (by decide) Fast.checks10945587820081.1 Fast.checks10945587820081.2

theorem p13150673934943 : Nat.Prime 13150673934943 :=
  Fast.prime_of_fast_checks 13150673934943 3 [2, 3, 19, 23, 29, 43, 4022063] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p19 (PrimeList.cons p23 (PrimeList.cons p29 (PrimeList.cons p43 (PrimeList.cons p4022063 PrimeList.nil))))))) (by decide) Fast.checks13150673934943.1 Fast.checks13150673934943.2

theorem p15453301603559 : Nat.Prime 15453301603559 :=
  Fast.prime_of_fast_checks 15453301603559 7 [2, 7, 13, 59, 1439122891] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p7 (PrimeList.cons p13 (PrimeList.cons p59 (PrimeList.cons p1439122891 PrimeList.nil))))) (by decide) Fast.checks15453301603559.1 Fast.checks15453301603559.2

theorem p17549724211163 : Nat.Prime 17549724211163 :=
  Fast.prime_of_fast_checks 17549724211163 2 [2, 11, 13, 61362672067] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p11 (PrimeList.cons p13 (PrimeList.cons p61362672067 PrimeList.nil)))) (by decide) Fast.checks17549724211163.1 Fast.checks17549724211163.2

theorem p25000236054967 : Nat.Prime 25000236054967 :=
  Fast.prime_of_fast_checks 25000236054967 3 [2, 3, 30467, 136761283] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p30467 (PrimeList.cons p136761283 PrimeList.nil)))) (by decide) Fast.checks25000236054967.1 Fast.checks25000236054967.2

theorem p30906603207119 : Nat.Prime 30906603207119 :=
  Fast.prime_of_fast_checks 30906603207119 17 [2, 15453301603559] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p15453301603559 PrimeList.nil)) (by decide) Fast.checks30906603207119.1 Fast.checks30906603207119.2

theorem p34061308015369 : Nat.Prime 34061308015369 :=
  Fast.prime_of_fast_checks 34061308015369 7 [2, 2, 2, 3, 1419221167307] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p1419221167307 PrimeList.nil))))) (by decide) Fast.checks34061308015369.1 Fast.checks34061308015369.2

theorem p35099448422327 : Nat.Prime 35099448422327 :=
  Fast.prime_of_fast_checks 35099448422327 5 [2, 17549724211163] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p17549724211163 PrimeList.nil)) (by decide) Fast.checks35099448422327.1 Fast.checks35099448422327.2

theorem p40151344941437 : Nat.Prime 40151344941437 :=
  Fast.prime_of_fast_checks 40151344941437 2 [2, 2, 10037836235359] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p10037836235359 PrimeList.nil))) (by decide) Fast.checks40151344941437.1 Fast.checks40151344941437.2

theorem p80238608334223 : Nat.Prime 80238608334223 :=
  Fast.prime_of_fast_checks 80238608334223 3 [2, 3, 13, 2441, 421425689] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p13 (PrimeList.cons p2441 (PrimeList.cons p421425689 PrimeList.nil))))) (by decide) Fast.checks80238608334223.1 Fast.checks80238608334223.2

theorem p151260523266829 : Nat.Prime 151260523266829 :=
  Fast.prime_of_fast_checks 151260523266829 2 [2, 2, 3, 701, 17981517269] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p701 (PrimeList.cons p17981517269 PrimeList.nil))))) (by decide) Fast.checks151260523266829.1 Fast.checks151260523266829.2

theorem p179986462138877 : Nat.Prime 179986462138877 :=
  Fast.prime_of_fast_checks 179986462138877 2 [2, 2, 313, 479, 300123497] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p313 (PrimeList.cons p479 (PrimeList.cons p300123497 PrimeList.nil))))) (by decide) Fast.checks179986462138877.1 Fast.checks179986462138877.2

theorem p401812451164373 : Nat.Prime 401812451164373 :=
  Fast.prime_of_fast_checks 401812451164373 2 [2, 2, 23, 4367526643091] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p23 (PrimeList.cons p4367526643091 PrimeList.nil)))) (by decide) Fast.checks401812451164373.1 Fast.checks401812451164373.2

theorem p642731573704721 : Nat.Prime 642731573704721 :=
  Fast.prime_of_fast_checks 642731573704721 3 [2, 2, 2, 2, 5, 23, 31, 811, 2689, 5167] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p23 (PrimeList.cons p31 (PrimeList.cons p811 (PrimeList.cons p2689 (PrimeList.cons p5167 PrimeList.nil)))))))))) (by decide) Fast.checks642731573704721.1 Fast.checks642731573704721.2

theorem p865750944461089 : Nat.Prime 865750944461089 :=
  Fast.prime_of_fast_checks 865750944461089 26 [2, 2, 2, 2, 2, 3, 7, 37, 48857, 712681] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p37 (PrimeList.cons p48857 (PrimeList.cons p712681 PrimeList.nil)))))))))) (by decide) Fast.checks865750944461089.1 Fast.checks865750944461089.2

theorem p975883888658759 : Nat.Prime 975883888658759 :=
  Fast.prime_of_fast_checks 975883888658759 11 [2, 277, 1761523264727] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p277 (PrimeList.cons p1761523264727 PrimeList.nil))) (by decide) Fast.checks975883888658759.1 Fast.checks975883888658759.2

theorem p1325686420607663 : Nat.Prime 1325686420607663 :=
  Fast.prime_of_fast_checks 1325686420607663 5 [2, 37, 557, 17749, 1812091] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p37 (PrimeList.cons p557 (PrimeList.cons p17749 (PrimeList.cons p1812091 PrimeList.nil))))) (by decide) Fast.checks1325686420607663.1 Fast.checks1325686420607663.2

theorem p1397488882640107 : Nat.Prime 1397488882640107 :=
  Fast.prime_of_fast_checks 1397488882640107 2 [2, 3, 1237, 25117, 7496519] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p1237 (PrimeList.cons p25117 (PrimeList.cons p7496519 PrimeList.nil))))) (by decide) Fast.checks1397488882640107.1 Fast.checks1397488882640107.2

theorem p1815846139625101 : Nat.Prime 1815846139625101 :=
  Fast.prime_of_fast_checks 1815846139625101 2 [2, 2, 3, 5, 5, 11, 619, 888944113] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p11 (PrimeList.cons p619 (PrimeList.cons p888944113 PrimeList.nil)))))))) (by decide) Fast.checks1815846139625101.1 Fast.checks1815846139625101.2

theorem p2325203384640397 : Nat.Prime 2325203384640397 :=
  Fast.prime_of_fast_checks 2325203384640397 6 [2, 2, 3, 13, 41, 1097, 3343, 99131] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p13 (PrimeList.cons p41 (PrimeList.cons p1097 (PrimeList.cons p3343 (PrimeList.cons p99131 PrimeList.nil)))))))) (by decide) Fast.checks2325203384640397.1 Fast.checks2325203384640397.2

theorem p2918326123267543 : Nat.Prime 2918326123267543 :=
  Fast.prime_of_fast_checks 2918326123267543 3 [2, 3, 3, 13, 67, 186141479989] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p13 (PrimeList.cons p67 (PrimeList.cons p186141479989 PrimeList.nil)))))) (by decide) Fast.checks2918326123267543.1 Fast.checks2918326123267543.2

theorem p4007134239501401 : Nat.Prime 4007134239501401 :=
  Fast.prime_of_fast_checks 4007134239501401 3 [2, 2, 2, 5, 5, 7, 17, 6217, 27081709] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p7 (PrimeList.cons p17 (PrimeList.cons p6217 (PrimeList.cons p27081709 PrimeList.nil))))))))) (by decide) Fast.checks4007134239501401.1 Fast.checks4007134239501401.2

theorem p6321028856880811 : Nat.Prime 6321028856880811 :=
  Fast.prime_of_fast_checks 6321028856880811 2 [2, 3, 5, 514271, 409708037] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p514271 (PrimeList.cons p409708037 PrimeList.nil))))) (by decide) Fast.checks6321028856880811.1 Fast.checks6321028856880811.2

theorem p11673304493070173 : Nat.Prime 11673304493070173 :=
  Fast.prime_of_fast_checks 11673304493070173 2 [2, 2, 2918326123267543] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2918326123267543 PrimeList.nil))) (by decide) Fast.checks11673304493070173.1 Fast.checks11673304493070173.2

theorem p21216515958415411 : Nat.Prime 21216515958415411 :=
  Fast.prime_of_fast_checks 21216515958415411 3 [2, 3, 5, 1291, 547805730917] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p1291 (PrimeList.cons p547805730917 PrimeList.nil))))) (by decide) Fast.checks21216515958415411.1 Fast.checks21216515958415411.2

theorem p33099139896129067 : Nat.Prime 33099139896129067 :=
  Fast.prime_of_fast_checks 33099139896129067 2 [2, 3, 43, 3135877, 40910801] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p43 (PrimeList.cons p3135877 (PrimeList.cons p40910801 PrimeList.nil))))) (by decide) Fast.checks33099139896129067.1 Fast.checks33099139896129067.2

theorem p78689618562013313 : Nat.Prime 78689618562013313 :=
  Fast.prime_of_fast_checks 78689618562013313 3 [2, 2, 2, 2, 2, 2, 2, 7, 17, 5166072647191] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p7 (PrimeList.cons p17 (PrimeList.cons p5166072647191 PrimeList.nil)))))))))) (by decide) Fast.checks78689618562013313.1 Fast.checks78689618562013313.2

theorem p116670566555814949 : Nat.Prime 116670566555814949 :=
  Fast.prime_of_fast_checks 116670566555814949 6 [2, 2, 3, 277, 35099448422327] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p277 (PrimeList.cons p35099448422327 PrimeList.nil))))) (by decide) Fast.checks116670566555814949.1 Fast.checks116670566555814949.2

theorem p381897287251477399 : Nat.Prime 381897287251477399 :=
  Fast.prime_of_fast_checks 381897287251477399 3 [2, 3, 3, 21216515958415411] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p21216515958415411 PrimeList.nil)))) (by decide) Fast.checks381897287251477399.1 Fast.checks381897287251477399.2

theorem p523324248881263997 : Nat.Prime 523324248881263997 :=
  Fast.prime_of_fast_checks 523324248881263997 2 [2, 2, 61, 827, 2593435927217] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p61 (PrimeList.cons p827 (PrimeList.cons p2593435927217 PrimeList.nil))))) (by decide) Fast.checks523324248881263997.1 Fast.checks523324248881263997.2

theorem p3032377486166955617 : Nat.Prime 3032377486166955617 :=
  Fast.prime_of_fast_checks 3032377486166955617 3 [2, 2, 2, 2, 2, 1181, 80238608334223] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p1181 (PrimeList.cons p80238608334223 PrimeList.nil))))))) (by decide) Fast.checks3032377486166955617.1 Fast.checks3032377486166955617.2

theorem p10693124043041367173 : Nat.Prime 10693124043041367173 :=
  Fast.prime_of_fast_checks 10693124043041367173 2 [2, 2, 7, 381897287251477399] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p7 (PrimeList.cons p381897287251477399 PrimeList.nil)))) (by decide) Fast.checks10693124043041367173.1 Fast.checks10693124043041367173.2

theorem p239546731635082756009 : Nat.Prime 239546731635082756009 :=
  Fast.prime_of_fast_checks 239546731635082756009 7 [2, 2, 2, 3, 3, 3, 31, 37, 37, 641, 40767429337] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p31 (PrimeList.cons p37 (PrimeList.cons p37 (PrimeList.cons p641 (PrimeList.cons p40767429337 PrimeList.nil))))))))))) (by decide) Fast.checks239546731635082756009.1 Fast.checks239546731635082756009.2

theorem p686839004064668148209 : Nat.Prime 686839004064668148209 :=
  Fast.prime_of_fast_checks 686839004064668148209 3 [2, 2, 2, 2, 97, 4669277, 94779321227] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p97 (PrimeList.cons p4669277 (PrimeList.cons p94779321227 PrimeList.nil))))))) (by decide) Fast.checks686839004064668148209.1 Fast.checks686839004064668148209.2

theorem p920276633015680158629 : Nat.Prime 920276633015680158629 :=
  Fast.prime_of_fast_checks 920276633015680158629 2 [2, 2, 19709, 11673304493070173] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p19709 (PrimeList.cons p11673304493070173 PrimeList.nil)))) (by decide) Fast.checks920276633015680158629.1 Fast.checks920276633015680158629.2

theorem p1000214322197392009397 : Nat.Prime 1000214322197392009397 :=
  Fast.prime_of_fast_checks 1000214322197392009397 2 [2, 2, 13, 17, 179, 6321028856880811] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p13 (PrimeList.cons p17 (PrimeList.cons p179 (PrimeList.cons p6321028856880811 PrimeList.nil)))))) (by decide) Fast.checks1000214322197392009397.1 Fast.checks1000214322197392009397.2

theorem p1270619137968639420419 : Nat.Prime 1270619137968639420419 :=
  Fast.prime_of_fast_checks 1270619137968639420419 2 [2, 523, 953, 4651, 321911, 851351] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p523 (PrimeList.cons p953 (PrimeList.cons p4651 (PrimeList.cons p321911 (PrimeList.cons p851351 PrimeList.nil)))))) (by decide) Fast.checks1270619137968639420419.1 Fast.checks1270619137968639420419.2

theorem p2000652976442726259943 : Nat.Prime 2000652976442726259943 :=
  Fast.prime_of_fast_checks 2000652976442726259943 5 [2, 3, 107, 100829, 30906603207119] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p107 (PrimeList.cons p100829 (PrimeList.cons p30906603207119 PrimeList.nil))))) (by decide) Fast.checks2000652976442726259943.1 Fast.checks2000652976442726259943.2

theorem p9191773915533324942017 : Nat.Prime 9191773915533324942017 :=
  Fast.prime_of_fast_checks 9191773915533324942017 3 [2, 2, 2, 2, 2, 2, 1231, 116670566555814949] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p1231 (PrimeList.cons p116670566555814949 PrimeList.nil)))))))) (by decide) Fast.checks9191773915533324942017.1 Fast.checks9191773915533324942017.2

theorem p20607566180656857380969 : Nat.Prime 20607566180656857380969 :=
  Fast.prime_of_fast_checks 20607566180656857380969 3 [2, 2, 2, 11, 397, 743, 983, 6599, 122386373] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p11 (PrimeList.cons p397 (PrimeList.cons p743 (PrimeList.cons p983 (PrimeList.cons p6599 (PrimeList.cons p122386373 PrimeList.nil))))))))) (by decide) Fast.checks20607566180656857380969.1 Fast.checks20607566180656857380969.2

theorem p42659098274048233163477 : Nat.Prime 42659098274048233163477 :=
  Fast.prime_of_fast_checks 42659098274048233163477 2 [2, 2, 23, 14009, 33099139896129067] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p23 (PrimeList.cons p14009 (PrimeList.cons p33099139896129067 PrimeList.nil))))) (by decide) Fast.checks42659098274048233163477.1 Fast.checks42659098274048233163477.2

theorem p54904726896682095775063 : Nat.Prime 54904726896682095775063 :=
  Fast.prime_of_fast_checks 54904726896682095775063 3 [2, 3, 3, 7, 7, 46957, 1325686420607663] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p7 (PrimeList.cons p46957 (PrimeList.cons p1325686420607663 PrimeList.nil))))))) (by decide) Fast.checks54904726896682095775063.1 Fast.checks54904726896682095775063.2

theorem p66263531076090315479537 : Nat.Prime 66263531076090315479537 :=
  Fast.prime_of_fast_checks 66263531076090315479537 3 [2, 2, 2, 2, 2351, 7673, 3515713, 65301529] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2351 (PrimeList.cons p7673 (PrimeList.cons p3515713 (PrimeList.cons p65301529 PrimeList.nil)))))))) (by decide) Fast.checks66263531076090315479537.1 Fast.checks66263531076090315479537.2

theorem p182274992437683144830959 : Nat.Prime 182274992437683144830959 :=
  Fast.prime_of_fast_checks 182274992437683144830959 3 [2, 3, 3, 947, 10693124043041367173] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p947 (PrimeList.cons p10693124043041367173 PrimeList.nil))))) (by decide) Fast.checks182274992437683144830959.1 Fast.checks182274992437683144830959.2

theorem p335475740870712679262717 : Nat.Prime 335475740870712679262717 :=
  Fast.prime_of_fast_checks 335475740870712679262717 2 [2, 2, 101305761269, 827879225891] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p101305761269 (PrimeList.cons p827879225891 PrimeList.nil)))) (by decide) Fast.checks335475740870712679262717.1 Fast.checks335475740870712679262717.2

theorem p433367468103270403345633 : Nat.Prime 433367468103270403345633 :=
  Fast.prime_of_fast_checks 433367468103270403345633 5 [2, 2, 2, 2, 2, 3, 11, 11, 43093, 865750944461089] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p11 (PrimeList.cons p11 (PrimeList.cons p43093 (PrimeList.cons p865750944461089 PrimeList.nil)))))))))) (by decide) Fast.checks433367468103270403345633.1 Fast.checks433367468103270403345633.2

theorem p2187299909252197737971509 : Nat.Prime 2187299909252197737971509 :=
  Fast.prime_of_fast_checks 2187299909252197737971509 2 [2, 2, 3, 182274992437683144830959] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p182274992437683144830959 PrimeList.nil)))) (by decide) Fast.checks2187299909252197737971509.1 Fast.checks2187299909252197737971509.2

theorem p30888079961614792919836297 : Nat.Prime 30888079961614792919836297 :=
  Fast.prime_of_fast_checks 30888079961614792919836297 5 [2, 2, 2, 3, 25169, 1273543, 40151344941437] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p25169 (PrimeList.cons p1273543 (PrimeList.cons p40151344941437 PrimeList.nil))))))) (by decide) Fast.checks30888079961614792919836297.1 Fast.checks30888079961614792919836297.2

theorem p748956723592276735533021961 : Nat.Prime 748956723592276735533021961 :=
  Fast.prime_of_fast_checks 748956723592276735533021961 11 [2, 2, 2, 3, 3, 5, 13, 233, 686839004064668148209] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p13 (PrimeList.cons p233 (PrimeList.cons p686839004064668148209 PrimeList.nil))))))))) (by decide) Fast.checks748956723592276735533021961.1 Fast.checks748956723592276735533021961.2

theorem p5226859545760210116297051809 : Nat.Prime 5226859545760210116297051809 :=
  Fast.prime_of_fast_checks 5226859545760210116297051809 3 [2, 2, 2, 2, 2, 128551, 1270619137968639420419] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p128551 (PrimeList.cons p1270619137968639420419 PrimeList.nil))))))) (by decide) Fast.checks5226859545760210116297051809.1 Fast.checks5226859545760210116297051809.2

theorem p224340750594714154642472794609 : Nat.Prime 224340750594714154642472794609 :=
  Fast.prime_of_fast_checks 224340750594714154642472794609 11 [2, 2, 2, 2, 3, 3, 3, 17, 461, 66263531076090315479537] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p17 (PrimeList.cons p461 (PrimeList.cons p66263531076090315479537 PrimeList.nil)))))))))) (by decide) Fast.checks224340750594714154642472794609.1 Fast.checks224340750594714154642472794609.2

theorem p271345743489953687884162964467 : Nat.Prime 271345743489953687884162964467 :=
  Fast.prime_of_fast_checks 271345743489953687884162964467 5 [2, 3, 7, 702869, 9191773915533324942017] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p702869 (PrimeList.cons p9191773915533324942017 PrimeList.nil))))) (by decide) Fast.checks271345743489953687884162964467.1 Fast.checks271345743489953687884162964467.2

theorem p1191991088777024549055070626757 : Nat.Prime 1191991088777024549055070626757 :=
  Fast.prime_of_fast_checks 1191991088777024549055070626757 6 [2, 2, 3, 17, 97, 139, 433367468103270403345633] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p17 (PrimeList.cons p97 (PrimeList.cons p139 (PrimeList.cons p433367468103270403345633 PrimeList.nil))))))) (by decide) Fast.checks1191991088777024549055070626757.1 Fast.checks1191991088777024549055070626757.2

theorem p164120434292045922807875281210829 : Nat.Prime 164120434292045922807875281210829 :=
  Fast.prime_of_fast_checks 164120434292045922807875281210829 3 [2, 2, 7, 23, 353, 360853, 2000652976442726259943] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p7 (PrimeList.cons p23 (PrimeList.cons p353 (PrimeList.cons p360853 (PrimeList.cons p2000652976442726259943 PrimeList.nil))))))) (by decide) Fast.checks164120434292045922807875281210829.1 Fast.checks164120434292045922807875281210829.2

theorem p14868985414677067755574519178011487 : Nat.Prime 14868985414677067755574519178011487 :=
  Fast.prime_of_fast_checks 14868985414677067755574519178011487 5 [2, 11, 21881029, 30888079961614792919836297] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p11 (PrimeList.cons p21881029 (PrimeList.cons p30888079961614792919836297 PrimeList.nil)))) (by decide) Fast.checks14868985414677067755574519178011487.1 Fast.checks14868985414677067755574519178011487.2

theorem p553181186463947759341564076756086681 : Nat.Prime 553181186463947759341564076756086681 :=
  Fast.prime_of_fast_checks 553181186463947759341564076756086681 13 [2, 2, 2, 3, 5, 19, 271, 18126533, 122920729, 401812451164373] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p19 (PrimeList.cons p271 (PrimeList.cons p18126533 (PrimeList.cons p122920729 (PrimeList.cons p401812451164373 PrimeList.nil)))))))))) (by decide) Fast.checks553181186463947759341564076756086681.1 Fast.checks553181186463947759341564076756086681.2

theorem p1174455481937074273373320681478881093 : Nat.Prime 1174455481937074273373320681478881093 :=
  Fast.prime_of_fast_checks 1174455481937074273373320681478881093 2 [2, 2, 3, 3, 66973, 11418857, 42659098274048233163477] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p66973 (PrimeList.cons p11418857 (PrimeList.cons p42659098274048233163477 PrimeList.nil))))))) (by decide) Fast.checks1174455481937074273373320681478881093.1 Fast.checks1174455481937074273373320681478881093.2

theorem p1996574319293026264734645158514098039 : Nat.Prime 1996574319293026264734645158514098039 :=
  Fast.prime_of_fast_checks 1996574319293026264734645158514098039 97 [2, 54319919, 13150673934943, 1397488882640107] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p54319919 (PrimeList.cons p13150673934943 (PrimeList.cons p1397488882640107 PrimeList.nil)))) (by decide) Fast.checks1996574319293026264734645158514098039.1 Fast.checks1996574319293026264734645158514098039.2

theorem p3993148638586052529469290317028196079 : Nat.Prime 3993148638586052529469290317028196079 :=
  Fast.prime_of_fast_checks 3993148638586052529469290317028196079 101 [2, 1996574319293026264734645158514098039] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p1996574319293026264734645158514098039 PrimeList.nil)) (by decide) Fast.checks3993148638586052529469290317028196079.1 Fast.checks3993148638586052529469290317028196079.2

theorem p4228039734973467384143954453323972319 : Nat.Prime 4228039734973467384143954453323972319 :=
  Fast.prime_of_fast_checks 4228039734973467384143954453323972319 17 [2, 353, 25000236054967, 239546731635082756009] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p353 (PrimeList.cons p25000236054967 (PrimeList.cons p239546731635082756009 PrimeList.nil)))) (by decide) Fast.checks4228039734973467384143954453323972319.1 Fast.checks4228039734973467384143954453323972319.2

theorem p7986297277172105058938580634056392159 : Nat.Prime 7986297277172105058938580634056392159 :=
  Fast.prime_of_fast_checks 7986297277172105058938580634056392159 113 [2, 3993148638586052529469290317028196079] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3993148638586052529469290317028196079 PrimeList.nil)) (by decide) Fast.checks7986297277172105058938580634056392159.1 Fast.checks7986297277172105058938580634056392159.2

theorem p134768766552279272869588548199701611713 : Nat.Prime 134768766552279272869588548199701611713 :=
  Fast.prime_of_fast_checks 134768766552279272869588548199701611713 5 [2, 2, 2, 2, 2, 2, 3, 34061308015369, 20607566180656857380969] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p34061308015369 (PrimeList.cons p20607566180656857380969 PrimeList.nil))))))))) (by decide) Fast.checks134768766552279272869588548199701611713.1 Fast.checks134768766552279272869588548199701611713.2

theorem p2156300264836468365913416771195225506903 : Nat.Prime 2156300264836468365913416771195225506903 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225506903 7 [2, 13, 41, 2700817927, 748956723592276735533021961] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p13 (PrimeList.cons p41 (PrimeList.cons p2700817927 (PrimeList.cons p748956723592276735533021961 PrimeList.nil))))) (by decide) Fast.checks2156300264836468365913416771195225506903.1 Fast.checks2156300264836468365913416771195225506903.2

theorem p2156300264836468365913416771195225686749 : Nat.Prime 2156300264836468365913416771195225686749 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225686749 6 [2, 2, 3, 3, 3, 17, 1174455481937074273373320681478881093] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p17 (PrimeList.cons p1174455481937074273373320681478881093 PrimeList.nil))))))) (by decide) Fast.checks2156300264836468365913416771195225686749.1 Fast.checks2156300264836468365913416771195225686749.2

theorem p2156300264836468365913416771195225694699 : Nat.Prime 2156300264836468365913416771195225694699 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225694699 2 [2, 3, 89, 479569, 2776729752239, 3032377486166955617] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p89 (PrimeList.cons p479569 (PrimeList.cons p2776729752239 (PrimeList.cons p3032377486166955617 PrimeList.nil)))))) (by decide) Fast.checks2156300264836468365913416771195225694699.1 Fast.checks2156300264836468365913416771195225694699.2

theorem p2156300264836468365913416771195225787409 : Nat.Prime 2156300264836468365913416771195225787409 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225787409 3 [2, 2, 2, 2, 134768766552279272869588548199701611713] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p134768766552279272869588548199701611713 PrimeList.nil))))) (by decide) Fast.checks2156300264836468365913416771195225787409.1 Fast.checks2156300264836468365913416771195225787409.2

theorem p2156300264836468365913416771195225805127 : Nat.Prime 2156300264836468365913416771195225805127 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225805127 5 [2, 317, 240139, 179986462138877, 78689618562013313] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p317 (PrimeList.cons p240139 (PrimeList.cons p179986462138877 (PrimeList.cons p78689618562013313 PrimeList.nil))))) (by decide) Fast.checks2156300264836468365913416771195225805127.1 Fast.checks2156300264836468365913416771195225805127.2

theorem p2156300264836468365913416771195225833797 : Nat.Prime 2156300264836468365913416771195225833797 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225833797 2 [2, 2, 3, 23, 197, 176777, 224340750594714154642472794609] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p23 (PrimeList.cons p197 (PrimeList.cons p176777 (PrimeList.cons p224340750594714154642472794609 PrimeList.nil))))))) (by decide) Fast.checks2156300264836468365913416771195225833797.1 Fast.checks2156300264836468365913416771195225833797.2

theorem p2156300264836468365913416771195225844741 : Nat.Prime 2156300264836468365913416771195225844741 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225844741 7 [2, 2, 3, 5, 2417, 14868985414677067755574519178011487] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p2417 (PrimeList.cons p14868985414677067755574519178011487 PrimeList.nil)))))) (by decide) Fast.checks2156300264836468365913416771195225844741.1 Fast.checks2156300264836468365913416771195225844741.2

theorem p2156300264836468365913416771195225854371 : Nat.Prime 2156300264836468365913416771195225854371 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225854371 2 [2, 3, 5, 31, 97, 137, 643, 271345743489953687884162964467] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p31 (PrimeList.cons p97 (PrimeList.cons p137 (PrimeList.cons p643 (PrimeList.cons p271345743489953687884162964467 PrimeList.nil)))))))) (by decide) Fast.checks2156300264836468365913416771195225854371.1 Fast.checks2156300264836468365913416771195225854371.2

theorem p2156300264836468365913416771195225854533 : Nat.Prime 2156300264836468365913416771195225854533 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225854533 2 [2, 2, 3, 17839, 10945587820081, 920276633015680158629] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p17839 (PrimeList.cons p10945587820081 (PrimeList.cons p920276633015680158629 PrimeList.nil)))))) (by decide) Fast.checks2156300264836468365913416771195225854533.1 Fast.checks2156300264836468365913416771195225854533.2

theorem p2156300264836468365913416771195225855671 : Nat.Prime 2156300264836468365913416771195225855671 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225855671 7 [2, 5, 311, 132650233, 5226859545760210116297051809] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p311 (PrimeList.cons p132650233 (PrimeList.cons p5226859545760210116297051809 PrimeList.nil))))) (by decide) Fast.checks2156300264836468365913416771195225855671.1 Fast.checks2156300264836468365913416771195225855671.2

theorem p2156300264836468365913416771195225872227 : Nat.Prime 2156300264836468365913416771195225872227 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225872227 3 [2, 3, 31, 59, 585710702347, 335475740870712679262717] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p31 (PrimeList.cons p59 (PrimeList.cons p585710702347 (PrimeList.cons p335475740870712679262717 PrimeList.nil)))))) (by decide) Fast.checks2156300264836468365913416771195225872227.1 Fast.checks2156300264836468365913416771195225872227.2

theorem p2156300264836468365913416771195225872251 : Nat.Prime 2156300264836468365913416771195225872251 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225872251 3 [2, 3, 5, 5, 5, 73, 151, 1301347, 205379410097, 975883888658759] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p5 (PrimeList.cons p73 (PrimeList.cons p151 (PrimeList.cons p1301347 (PrimeList.cons p205379410097 (PrimeList.cons p975883888658759 PrimeList.nil)))))))))) (by decide) Fast.checks2156300264836468365913416771195225872251.1 Fast.checks2156300264836468365913416771195225872251.2

theorem p2156300264836468365913416771195225875987 : Nat.Prime 2156300264836468365913416771195225875987 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225875987 2 [2, 269, 4007134239501401, 1000214322197392009397] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p269 (PrimeList.cons p4007134239501401 (PrimeList.cons p1000214322197392009397 PrimeList.nil)))) (by decide) Fast.checks2156300264836468365913416771195225875987.1 Fast.checks2156300264836468365913416771195225875987.2

theorem p2156300264836468365913416771195225876397 : Nat.Prime 2156300264836468365913416771195225876397 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225876397 2 [2, 2, 3, 3, 3, 3, 3, 7, 1931, 164120434292045922807875281210829] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p7 (PrimeList.cons p1931 (PrimeList.cons p164120434292045922807875281210829 PrimeList.nil)))))))))) (by decide) Fast.checks2156300264836468365913416771195225876397.1 Fast.checks2156300264836468365913416771195225876397.2

theorem p2156300264836468365913416771195225878563 : Nat.Prime 2156300264836468365913416771195225878563 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225878563 2 [2, 3, 307928087, 642731573704721, 1815846139625101] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p307928087 (PrimeList.cons p642731573704721 (PrimeList.cons p1815846139625101 PrimeList.nil))))) (by decide) Fast.checks2156300264836468365913416771195225878563.1 Fast.checks2156300264836468365913416771195225878563.2

theorem p2156300264836468365913416771195225879793 : Nat.Prime 2156300264836468365913416771195225879793 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225879793 5 [2, 2, 2, 2, 3, 71, 530807, 1191991088777024549055070626757] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p71 (PrimeList.cons p530807 (PrimeList.cons p1191991088777024549055070626757 PrimeList.nil)))))))) (by decide) Fast.checks2156300264836468365913416771195225879793.1 Fast.checks2156300264836468365913416771195225879793.2

theorem p2156300264836468365913416771195225881057 : Nat.Prime 2156300264836468365913416771195225881057 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225881057 3 [2, 2, 2, 2, 2, 67, 67, 490985491, 13148616161, 2325203384640397] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p67 (PrimeList.cons p67 (PrimeList.cons p490985491 (PrimeList.cons p13148616161 (PrimeList.cons p2325203384640397 PrimeList.nil)))))))))) (by decide) Fast.checks2156300264836468365913416771195225881057.1 Fast.checks2156300264836468365913416771195225881057.2

theorem p2156300264836468365913416771195225881741 : Nat.Prime 2156300264836468365913416771195225881741 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225881741 2 [2, 2, 5, 73, 9337, 2880973649, 54904726896682095775063] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p5 (PrimeList.cons p73 (PrimeList.cons p9337 (PrimeList.cons p2880973649 (PrimeList.cons p54904726896682095775063 PrimeList.nil))))))) (by decide) Fast.checks2156300264836468365913416771195225881741.1 Fast.checks2156300264836468365913416771195225881741.2

theorem p2156300264836468365913416771195225882539 : Nat.Prime 2156300264836468365913416771195225882539 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225882539 2 [2, 1949, 553181186463947759341564076756086681] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p1949 (PrimeList.cons p553181186463947759341564076756086681 PrimeList.nil))) (by decide) Fast.checks2156300264836468365913416771195225882539.1 Fast.checks2156300264836468365913416771195225882539.2

theorem p2156300264836468365913416771195225882629 : Nat.Prime 2156300264836468365913416771195225882629 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225882629 2 [2, 2, 11, 13, 47623, 151260523266829, 523324248881263997] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p11 (PrimeList.cons p13 (PrimeList.cons p47623 (PrimeList.cons p151260523266829 (PrimeList.cons p523324248881263997 PrimeList.nil))))))) (by decide) Fast.checks2156300264836468365913416771195225882629.1 Fast.checks2156300264836468365913416771195225882629.2

theorem p2156300264836468365913416771195225882691 : Nat.Prime 2156300264836468365913416771195225882691 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225882691 3 [2, 3, 5, 17, 4228039734973467384143954453323972319] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p17 (PrimeList.cons p4228039734973467384143954453323972319 PrimeList.nil))))) (by decide) Fast.checks2156300264836468365913416771195225882691.1 Fast.checks2156300264836468365913416771195225882691.2

theorem p2156300264836468365913416771195225882737 : Nat.Prime 2156300264836468365913416771195225882737 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225882737 3 [2, 2, 2, 2, 29, 191, 11123707321, 2187299909252197737971509] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p2 (PrimeList.cons p29 (PrimeList.cons p191 (PrimeList.cons p11123707321 (PrimeList.cons p2187299909252197737971509 PrimeList.nil)))))))) (by decide) Fast.checks2156300264836468365913416771195225882737.1 Fast.checks2156300264836468365913416771195225882737.2

theorem p2156300264836468365913416771195225882931 : Nat.Prime 2156300264836468365913416771195225882931 :=
  Fast.prime_of_fast_checks 2156300264836468365913416771195225882931 7 [2, 3, 3, 3, 5, 7986297277172105058938580634056392159] (by decide)
    (PrimeList.cons p2 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p3 (PrimeList.cons p5 (PrimeList.cons p7986297277172105058938580634056392159 PrimeList.nil)))))) (by decide) Fast.checks2156300264836468365913416771195225882931.1 Fast.checks2156300264836468365913416771195225882931.2

def Represents (n : Nat) : Prop := ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
  (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n

theorem rep00 : Represents 2156300264836468365913416771195225883168 := by
  exact ⟨2156300264836468365913416771195225882931,13,3,p2156300264836468365913416771195225882931,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep01 : Represents 2156300264836468365913416771195225883169 := by
  exact ⟨2156300264836468365913416771195225881741,16,8,p2156300264836468365913416771195225881741,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep02 : Represents 2156300264836468365913416771195225883170 := by
  exact ⟨2156300264836468365913416771195225787409,25,12,p2156300264836468365913416771195225787409,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep03 : Represents 2156300264836468365913416771195225883171 := by
  exact ⟨2156300264836468365913416771195225876397,20,4,p2156300264836468365913416771195225876397,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep04 : Represents 2156300264836468365913416771195225883172 := by
  exact ⟨2156300264836468365913416771195225855671,20,12,p2156300264836468365913416771195225855671,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep05 : Represents 2156300264836468365913416771195225883173 := by
  exact ⟨2156300264836468365913416771195225882931,13,4,p2156300264836468365913416771195225882931,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep06 : Represents 2156300264836468365913416771195225883174 := by
  exact ⟨2156300264836468365913416771195225882539,15,5,p2156300264836468365913416771195225882539,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inr (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep07 : Represents 2156300264836468365913416771195225883175 := by
  exact ⟨2156300264836468365913416771195225882629,14,7,p2156300264836468365913416771195225882629,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep08 : Represents 2156300264836468365913416771195225883176 := by
  exact ⟨2156300264836468365913416771195225686749,27,4,p2156300264836468365913416771195225686749,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inr (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep09 : Represents 2156300264836468365913416771195225883177 := by
  exact ⟨2156300264836468365913416771195225805127,25,10,p2156300264836468365913416771195225805127,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep10 : Represents 2156300264836468365913416771195225883178 := by
  exact ⟨2156300264836468365913416771195225882737,14,6,p2156300264836468365913416771195225882737,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep11 : Represents 2156300264836468365913416771195225883179 := by
  exact ⟨2156300264836468365913416771195225882737,2,8,p2156300264836468365913416771195225882737,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep12 : Represents 2156300264836468365913416771195225883180 := by
  exact ⟨2156300264836468365913416771195225882737,3,8,p2156300264836468365913416771195225882737,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inr (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep13 : Represents 2156300264836468365913416771195225883181 := by
  exact ⟨2156300264836468365913416771195225882737,4,8,p2156300264836468365913416771195225882737,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep14 : Represents 2156300264836468365913416771195225883182 := by
  exact ⟨2156300264836468365913416771195225872227,21,4,p2156300264836468365913416771195225872227,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inr (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep15 : Represents 2156300264836468365913416771195225883183 := by
  exact ⟨2156300264836468365913416771195225882737,5,8,p2156300264836468365913416771195225882737,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep16 : Represents 2156300264836468365913416771195225883184 := by
  exact ⟨2156300264836468365913416771195225506903,19,15,p2156300264836468365913416771195225506903,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep17 : Represents 2156300264836468365913416771195225883185 := by
  exact ⟨2156300264836468365913416771195225878563,17,10,p2156300264836468365913416771195225878563,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep18 : Represents 2156300264836468365913416771195225883186 := by
  exact ⟨2156300264836468365913416771195225882737,6,8,p2156300264836468365913416771195225882737,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inr (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep19 : Represents 2156300264836468365913416771195225883187 := by
  exact ⟨2156300264836468365913416771195225882691,10,8,p2156300264836468365913416771195225882691,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep20 : Represents 2156300264836468365913416771195225883188 := by
  exact ⟨2156300264836468365913416771195225844741,22,12,p2156300264836468365913416771195225844741,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep21 : Represents 2156300264836468365913416771195225883189 := by
  exact ⟨2156300264836468365913416771195225882931,11,7,p2156300264836468365913416771195225882931,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep22 : Represents 2156300264836468365913416771195225883190 := by
  exact ⟨2156300264836468365913416771195225833797,23,12,p2156300264836468365913416771195225833797,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep23 : Represents 2156300264836468365913416771195225883191 := by
  exact ⟨2156300264836468365913416771195225882737,7,8,p2156300264836468365913416771195225882737,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep24 : Represents 2156300264836468365913416771195225883192 := by
  exact ⟨2156300264836468365913416771195225686749,27,5,p2156300264836468365913416771195225686749,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inr (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep25 : Represents 2156300264836468365913416771195225883193 := by
  exact ⟨2156300264836468365913416771195225875987,19,10,p2156300264836468365913416771195225875987,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep26 : Represents 2156300264836468365913416771195225883194 := by
  exact ⟨2156300264836468365913416771195225854533,23,3,p2156300264836468365913416771195225854533,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep27 : Represents 2156300264836468365913416771195225883195 := by
  exact ⟨2156300264836468365913416771195225879793,14,10,p2156300264836468365913416771195225879793,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep28 : Represents 2156300264836468365913416771195225883196 := by
  exact ⟨2156300264836468365913416771195225694699,24,14,p2156300264836468365913416771195225694699,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inr (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep29 : Represents 2156300264836468365913416771195225883197 := by
  exact ⟨2156300264836468365913416771195225854371,23,7,p2156300264836468365913416771195225854371,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep30 : Represents 2156300264836468365913416771195225883198 := by
  exact ⟨2156300264836468365913416771195225872251,21,2,p2156300264836468365913416771195225872251,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inr (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep31 : Represents 2156300264836468365913416771195225883199 := by
  exact ⟨2156300264836468365913416771195225882737,8,8,p2156300264836468365913416771195225882737,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem rep32 : Represents 2156300264836468365913416771195225883200 := by
  exact ⟨2156300264836468365913416771195225881057,16,9,p2156300264836468365913416771195225881057,Nat.odd_iff.mpr (by decide),by decide,by decide,
    Or.inl (Nat.odd_iff.mpr (by decide)),by decide⟩

theorem represents_block (n : Nat) (lo : 2156300264836468365913416771195225883168 ≤ n) (hi : n ≤ 2156300264836468365913416771195225883200) : Represents n := by
  by_cases h0 : n = 2156300264836468365913416771195225883168
  · exact h0 ▸ rep00
  by_cases h1 : n = 2156300264836468365913416771195225883169
  · exact h1 ▸ rep01
  by_cases h2 : n = 2156300264836468365913416771195225883170
  · exact h2 ▸ rep02
  by_cases h3 : n = 2156300264836468365913416771195225883171
  · exact h3 ▸ rep03
  by_cases h4 : n = 2156300264836468365913416771195225883172
  · exact h4 ▸ rep04
  by_cases h5 : n = 2156300264836468365913416771195225883173
  · exact h5 ▸ rep05
  by_cases h6 : n = 2156300264836468365913416771195225883174
  · exact h6 ▸ rep06
  by_cases h7 : n = 2156300264836468365913416771195225883175
  · exact h7 ▸ rep07
  by_cases h8 : n = 2156300264836468365913416771195225883176
  · exact h8 ▸ rep08
  by_cases h9 : n = 2156300264836468365913416771195225883177
  · exact h9 ▸ rep09
  by_cases h10 : n = 2156300264836468365913416771195225883178
  · exact h10 ▸ rep10
  by_cases h11 : n = 2156300264836468365913416771195225883179
  · exact h11 ▸ rep11
  by_cases h12 : n = 2156300264836468365913416771195225883180
  · exact h12 ▸ rep12
  by_cases h13 : n = 2156300264836468365913416771195225883181
  · exact h13 ▸ rep13
  by_cases h14 : n = 2156300264836468365913416771195225883182
  · exact h14 ▸ rep14
  by_cases h15 : n = 2156300264836468365913416771195225883183
  · exact h15 ▸ rep15
  by_cases h16 : n = 2156300264836468365913416771195225883184
  · exact h16 ▸ rep16
  by_cases h17 : n = 2156300264836468365913416771195225883185
  · exact h17 ▸ rep17
  by_cases h18 : n = 2156300264836468365913416771195225883186
  · exact h18 ▸ rep18
  by_cases h19 : n = 2156300264836468365913416771195225883187
  · exact h19 ▸ rep19
  by_cases h20 : n = 2156300264836468365913416771195225883188
  · exact h20 ▸ rep20
  by_cases h21 : n = 2156300264836468365913416771195225883189
  · exact h21 ▸ rep21
  by_cases h22 : n = 2156300264836468365913416771195225883190
  · exact h22 ▸ rep22
  by_cases h23 : n = 2156300264836468365913416771195225883191
  · exact h23 ▸ rep23
  by_cases h24 : n = 2156300264836468365913416771195225883192
  · exact h24 ▸ rep24
  by_cases h25 : n = 2156300264836468365913416771195225883193
  · exact h25 ▸ rep25
  by_cases h26 : n = 2156300264836468365913416771195225883194
  · exact h26 ▸ rep26
  by_cases h27 : n = 2156300264836468365913416771195225883195
  · exact h27 ▸ rep27
  by_cases h28 : n = 2156300264836468365913416771195225883196
  · exact h28 ▸ rep28
  by_cases h29 : n = 2156300264836468365913416771195225883197
  · exact h29 ▸ rep29
  by_cases h30 : n = 2156300264836468365913416771195225883198
  · exact h30 ▸ rep30
  by_cases h31 : n = 2156300264836468365913416771195225883199
  · exact h31 ▸ rep31
  have hn : n = 2156300264836468365913416771195225883200 := by omega
  exact hn ▸ rep32

theorem no_small_shift (n c : Nat) (lo : 2156300264836468365913416771195225883168 ≤ n) (hi : n ≤ 2156300264836468365913416771195225883200)
    (hc : 2 ≤ c) (hc' : c ≤ 64) : ¬ (n - c).Prime := by
  let d := 2156300264836468365913416771195225883200 - n + c
  have dl : 2 ≤ d := by dsimp [d]; omega
  have dh : d < 97 := by dsimp [d]; omega
  have tbl : (List.range 97).all (fun k => decide (k < 2 ∨ k ∣ 2156300264836468365913416771195225883200)) = true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp tbl d (List.mem_range.mpr dh))
  have dv : d ∣ 2156300264836468365913416771195225883200 := h.resolve_left (by omega)
  have rem : d ∣ n-c := by
    rw [show n-c = 2156300264836468365913416771195225883200 - d by dsimp [d]; omega]
    exact Nat.dvd_sub dv (dvd_refl d)
  intro prime
  rcases (Nat.dvd_prime prime).mp rem with h | h <;> omega

end A154258.Block.Lucas

#print axioms A154258.Block.Lucas.prime_of_checks

#print axioms A154258.Block.Lucas.represents_block

#print axioms A154258.Block.Lucas.no_small_shift

#print axioms A154258.Block.Lucas.Fast.prime_of_fast_checks
