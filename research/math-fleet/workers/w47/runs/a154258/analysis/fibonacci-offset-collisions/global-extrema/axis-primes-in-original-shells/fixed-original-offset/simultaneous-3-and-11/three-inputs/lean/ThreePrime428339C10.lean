import Mathlib
import ThreePrime428339C9
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime428339
open A154258.KernelPratt

theorem prime30579048887 : Nat.Prime 30579048887 := by
  apply prime_of_checked 30579048887 5 [2,15289524443] (by decide +kernel)
  · exact @power_one 30579048887 5 (30579048887-1) [false,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 30579048887)^((30579048887-1)/2) ≠ 1 :=
      @power_ne_one 30579048887 5 ((30579048887-1)/2) [true,true,false,true,true,false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15289524443 : (5 : ZMod 30579048887)^((30579048887-1)/15289524443) ≠ 1 :=
      @power_ne_one 30579048887 5 ((30579048887-1)/15289524443) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime15289524443,h15289524443,True.intro⟩

theorem prime37630754419 : Nat.Prime 37630754419 := by
  apply prime_of_checked 37630754419 2 [2,3,19,330094337] (by decide +kernel)
  · exact @power_one 37630754419 2 (37630754419-1) [false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 37630754419)^((37630754419-1)/2) ≠ 1 :=
      @power_ne_one 37630754419 2 ((37630754419-1)/2) [true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 37630754419)^((37630754419-1)/3) ≠ 1 :=
      @power_ne_one 37630754419 2 ((37630754419-1)/3) [false,true,true,false,false,true,false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 37630754419)^((37630754419-1)/19) ≠ 1 :=
      @power_ne_one 37630754419 2 ((37630754419-1)/19) [false,true,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h330094337 : (2 : ZMod 37630754419)^((37630754419-1)/330094337) ≠ 1 :=
      @power_ne_one 37630754419 2 ((37630754419-1)/330094337) [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime19,h19,prime330094337,h330094337,True.intro⟩

theorem prime41740445063 : Nat.Prime 41740445063 := by
  apply prime_of_checked 41740445063 5 [2,457,45667883] (by decide +kernel)
  · exact @power_one 41740445063 5 (41740445063-1) [false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 41740445063)^((41740445063-1)/2) ≠ 1 :=
      @power_ne_one 41740445063 5 ((41740445063-1)/2) [true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h457 : (5 : ZMod 41740445063)^((41740445063-1)/457) ≠ 1 :=
      @power_ne_one 41740445063 5 ((41740445063-1)/457) [false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h45667883 : (5 : ZMod 41740445063)^((41740445063-1)/45667883) ≠ 1 :=
      @power_ne_one 41740445063 5 ((41740445063-1)/45667883) [false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime457,h457,prime45667883,h45667883,True.intro⟩

theorem prime43770621563 : Nat.Prime 43770621563 := by
  apply prime_of_checked 43770621563 2 [2,29,139,5429251] (by decide +kernel)
  · exact @power_one 43770621563 2 (43770621563-1) [false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 43770621563)^((43770621563-1)/2) ≠ 1 :=
      @power_ne_one 43770621563 2 ((43770621563-1)/2) [true,false,true,true,true,true,false,false,true,true,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 43770621563)^((43770621563-1)/29) ≠ 1 :=
      @power_ne_one 43770621563 2 ((43770621563-1)/29) [false,true,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h139 : (2 : ZMod 43770621563)^((43770621563-1)/139) ≠ 1 :=
      @power_ne_one 43770621563 2 ((43770621563-1)/139) [false,true,true,true,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5429251 : (2 : ZMod 43770621563)^((43770621563-1)/5429251) ≠ 1 :=
      @power_ne_one 43770621563 2 ((43770621563-1)/5429251) [false,true,true,true,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime29,h29,prime139,h139,prime5429251,h5429251,True.intro⟩

theorem prime43770621571 : Nat.Prime 43770621571 := by
  apply prime_of_checked 43770621571 3 [2,3,5,13,112232363] (by decide +kernel)
  · exact @power_one 43770621571 3 (43770621571-1) [false,true,false,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 43770621571)^((43770621571-1)/2) ≠ 1 :=
      @power_ne_one 43770621571 3 ((43770621571-1)/2) [true,false,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 43770621571)^((43770621571-1)/3) ≠ 1 :=
      @power_ne_one 43770621571 3 ((43770621571-1)/3) [false,true,true,false,true,false,true,true,false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 43770621571)^((43770621571-1)/5) ≠ 1 :=
      @power_ne_one 43770621571 3 ((43770621571-1)/5) [false,true,false,true,true,false,false,false,false,true,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 43770621571)^((43770621571-1)/13) ≠ 1 :=
      @power_ne_one 43770621571 3 ((43770621571-1)/13) [false,true,false,true,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h112232363 : (3 : ZMod 43770621571)^((43770621571-1)/112232363) ≠ 1 :=
      @power_ne_one 43770621571 3 ((43770621571-1)/112232363) [false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime13,h13,prime112232363,h112232363,True.intro⟩

theorem prime43890064403 : Nat.Prime 43890064403 := by
  apply prime_of_checked 43890064403 2 [2,21945032201] (by decide +kernel)
  · exact @power_one 43890064403 2 (43890064403-1) [false,true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 43890064403)^((43890064403-1)/2) ≠ 1 :=
      @power_ne_one 43890064403 2 ((43890064403-1)/2) [true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21945032201 : (2 : ZMod 43890064403)^((43890064403-1)/21945032201) ≠ 1 :=
      @power_ne_one 43890064403 2 ((43890064403-1)/21945032201) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime21945032201,h21945032201,True.intro⟩

theorem prime43890436439 : Nat.Prime 43890436439 := by
  apply prime_of_checked 43890436439 11 [2,15739,1394321] (by decide +kernel)
  · exact @power_one 43890436439 11 (43890436439-1) [false,true,true,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 43890436439)^((43890436439-1)/2) ≠ 1 :=
      @power_ne_one 43890436439 11 ((43890436439-1)/2) [true,true,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h15739 : (11 : ZMod 43890436439)^((43890436439-1)/15739) ≠ 1 :=
      @power_ne_one 43890436439 11 ((43890436439-1)/15739) [false,true,false,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1394321 : (11 : ZMod 43890436439)^((43890436439-1)/1394321) ≠ 1 :=
      @power_ne_one 43890436439 11 ((43890436439-1)/1394321) [false,true,true,false,true,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime15739,h15739,prime1394321,h1394321,True.intro⟩

theorem prime82469635163 : Nat.Prime 82469635163 := by
  apply prime_of_checked 82469635163 2 [2,127,324683603] (by decide +kernel)
  · exact @power_one 82469635163 2 (82469635163-1) [false,true,false,true,true,false,true,false,false,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 82469635163)^((82469635163-1)/2) ≠ 1 :=
      @power_ne_one 82469635163 2 ((82469635163-1)/2) [true,false,true,true,false,true,false,false,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (2 : ZMod 82469635163)^((82469635163-1)/127) ≠ 1 :=
      @power_ne_one 82469635163 2 ((82469635163-1)/127) [false,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,false,false,true,false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h324683603 : (2 : ZMod 82469635163)^((82469635163-1)/324683603) ≠ 1 :=
      @power_ne_one 82469635163 2 ((82469635163-1)/324683603) [false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime127,h127,prime324683603,h324683603,True.intro⟩

theorem prime82470456281 : Nat.Prime 82470456281 := by
  apply prime_of_checked 82470456281 3 [2,2,2,5,181,11390947] (by decide +kernel)
  · exact @power_one 82470456281 3 (82470456281-1) [false,false,false,true,true,false,true,true,true,true,false,true,false,false,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 82470456281)^((82470456281-1)/2) ≠ 1 :=
      @power_ne_one 82470456281 3 ((82470456281-1)/2) [false,false,true,true,false,true,true,true,true,false,true,false,false,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 82470456281)^((82470456281-1)/5) ≠ 1 :=
      @power_ne_one 82470456281 3 ((82470456281-1)/5) [false,false,false,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h181 : (3 : ZMod 82470456281)^((82470456281-1)/181) ≠ 1 :=
      @power_ne_one 82470456281 3 ((82470456281-1)/181) [false,false,false,true,true,true,true,false,true,true,false,true,true,true,true,false,false,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11390947 : (3 : ZMod 82470456281)^((82470456281-1)/11390947) ≠ 1 :=
      @power_ne_one 82470456281 3 ((82470456281-1)/11390947) [false,false,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime181,h181,prime11390947,h11390947,True.intro⟩

theorem prime82470466601 : Nat.Prime 82470466601 := by
  apply prime_of_checked 82470466601 6 [2,2,2,5,5,1697,242989] (by decide +kernel)
  · exact @power_one 82470466601 6 (82470466601-1) [false,false,false,true,false,true,false,false,false,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 82470466601)^((82470466601-1)/2) ≠ 1 :=
      @power_ne_one 82470466601 6 ((82470466601-1)/2) [false,false,true,false,true,false,false,false,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 82470466601)^((82470466601-1)/5) ≠ 1 :=
      @power_ne_one 82470466601 6 ((82470466601-1)/5) [false,false,false,true,false,false,false,false,false,false,true,false,false,true,true,true,true,true,true,true,true,false,false,false,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1697 : (6 : ZMod 82470466601)^((82470466601-1)/1697) ≠ 1 :=
      @power_ne_one 82470466601 6 ((82470466601-1)/1697) [false,false,false,true,false,true,false,false,true,true,false,true,false,false,false,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h242989 : (6 : ZMod 82470466601)^((82470466601-1)/242989) ≠ 1 :=
      @power_ne_one 82470466601 6 ((82470466601-1)/242989) [false,false,false,true,false,false,true,true,true,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime1697,h1697,prime242989,h242989,True.intro⟩

theorem prime82470467059 : Nat.Prime 82470467059 := by
  apply prime_of_checked 82470467059 3 [2,3,7,10429,188281] (by decide +kernel)
  · exact @power_one 82470467059 3 (82470467059-1) [false,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 82470467059)^((82470467059-1)/2) ≠ 1 :=
      @power_ne_one 82470467059 3 ((82470467059-1)/2) [true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 82470467059)^((82470467059-1)/3) ≠ 1 :=
      @power_ne_one 82470467059 3 ((82470467059-1)/3) [false,true,true,false,false,true,false,true,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false,true,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 82470467059)^((82470467059-1)/7) ≠ 1 :=
      @power_ne_one 82470467059 3 ((82470467059-1)/7) [false,true,true,true,true,true,true,true,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10429 : (3 : ZMod 82470467059)^((82470467059-1)/10429) ≠ 1 :=
      @power_ne_one 82470467059 3 ((82470467059-1)/10429) [false,true,false,true,true,false,true,true,true,false,false,true,false,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h188281 : (3 : ZMod 82470467059)^((82470467059-1)/188281) ≠ 1 :=
      @power_ne_one 82470467059 3 ((82470467059-1)/188281) [false,true,false,false,false,false,false,false,true,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime10429,h10429,prime188281,h188281,True.intro⟩

theorem prime85444014371 : Nat.Prime 85444014371 := by
  apply prime_of_checked 85444014371 2 [2,5,11,13,2741,21799] (by decide +kernel)
  · exact @power_one 85444014371 2 (85444014371-1) [false,true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 85444014371)^((85444014371-1)/2) ≠ 1 :=
      @power_ne_one 85444014371 2 ((85444014371-1)/2) [true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 85444014371)^((85444014371-1)/5) ≠ 1 :=
      @power_ne_one 85444014371 2 ((85444014371-1)/5) [false,true,false,true,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 85444014371)^((85444014371-1)/11) ≠ 1 :=
      @power_ne_one 85444014371 2 ((85444014371-1)/11) [false,true,true,false,false,true,false,true,false,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 85444014371)^((85444014371-1)/13) ≠ 1 :=
      @power_ne_one 85444014371 2 ((85444014371-1)/13) [false,true,false,true,false,true,false,false,true,true,false,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2741 : (2 : ZMod 85444014371)^((85444014371-1)/2741) ≠ 1 :=
      @power_ne_one 85444014371 2 ((85444014371-1)/2741) [false,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h21799 : (2 : ZMod 85444014371)^((85444014371-1)/21799) ≠ 1 :=
      @power_ne_one 85444014371 2 ((85444014371-1)/21799) [false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime11,h11,prime13,h13,prime2741,h2741,prime21799,h21799,True.intro⟩

theorem prime87844439909 : Nat.Prime 87844439909 := by
  apply prime_of_checked 87844439909 2 [2,2,59,11939,31177] (by decide +kernel)
  · exact @power_one 87844439909 2 (87844439909-1) [false,false,true,false,false,true,true,false,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 87844439909)^((87844439909-1)/2) ≠ 1 :=
      @power_ne_one 87844439909 2 ((87844439909-1)/2) [false,true,false,false,true,true,false,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 87844439909)^((87844439909-1)/59) ≠ 1 :=
      @power_ne_one 87844439909 2 ((87844439909-1)/59) [false,false,true,true,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,true,true,true,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11939 : (2 : ZMod 87844439909)^((87844439909-1)/11939) ≠ 1 :=
      @power_ne_one 87844439909 2 ((87844439909-1)/11939) [false,false,true,true,false,false,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31177 : (2 : ZMod 87844439909)^((87844439909-1)/31177) ≠ 1 :=
      @power_ne_one 87844439909 2 ((87844439909-1)/31177) [false,false,true,false,false,false,true,false,false,true,true,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime59,h59,prime11939,h11939,prime31177,h31177,True.intro⟩

theorem prime90662153573 : Nat.Prime 90662153573 := by
  apply prime_of_checked 90662153573 2 [2,2,23,985458191] (by decide +kernel)
  · exact @power_one 90662153573 2 (90662153573-1) [false,false,true,false,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 90662153573)^((90662153573-1)/2) ≠ 1 :=
      @power_ne_one 90662153573 2 ((90662153573-1)/2) [false,true,false,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 90662153573)^((90662153573-1)/23) ≠ 1 :=
      @power_ne_one 90662153573 2 ((90662153573-1)/23) [false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h985458191 : (2 : ZMod 90662153573)^((90662153573-1)/985458191) ≠ 1 :=
      @power_ne_one 90662153573 2 ((90662153573-1)/985458191) [false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime23,h23,prime985458191,h985458191,True.intro⟩

theorem prime91603165169 : Nat.Prime 91603165169 := by
  apply prime_of_checked 91603165169 3 [2,2,2,2,283,20230381] (by decide +kernel)
  · exact @power_one 91603165169 3 (91603165169-1) [false,false,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 91603165169)^((91603165169-1)/2) ≠ 1 :=
      @power_ne_one 91603165169 3 ((91603165169-1)/2) [false,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (3 : ZMod 91603165169)^((91603165169-1)/283) ≠ 1 :=
      @power_ne_one 91603165169 3 ((91603165169-1)/283) [false,false,false,false,true,false,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h20230381 : (3 : ZMod 91603165169)^((91603165169-1)/20230381) ≠ 1 :=
      @power_ne_one 91603165169 3 ((91603165169-1)/20230381) [false,false,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime283,h283,prime20230381,h20230381,True.intro⟩

theorem prime91736475749 : Nat.Prime 91736475749 := by
  apply prime_of_checked 91736475749 2 [2,2,79,290305303] (by decide +kernel)
  · exact @power_one 91736475749 2 (91736475749-1) [false,false,true,false,false,true,true,false,false,false,false,true,false,false,false,true,true,true,false,true,false,true,true,true,true,true,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 91736475749)^((91736475749-1)/2) ≠ 1 :=
      @power_ne_one 91736475749 2 ((91736475749-1)/2) [false,true,false,false,true,true,false,false,false,false,true,false,false,false,true,true,true,false,true,false,true,true,true,true,true,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (2 : ZMod 91736475749)^((91736475749-1)/79) ≠ 1 :=
      @power_ne_one 91736475749 2 ((91736475749-1)/79) [false,false,true,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h290305303 : (2 : ZMod 91736475749)^((91736475749-1)/290305303) ≠ 1 :=
      @power_ne_one 91736475749 2 ((91736475749-1)/290305303) [false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime79,h79,prime290305303,h290305303,True.intro⟩

theorem prime91737148661 : Nat.Prime 91737148661 := by
  apply prime_of_checked 91737148661 2 [2,2,5,31,147963143] (by decide +kernel)
  · exact @power_one 91737148661 2 (91737148661-1) [false,false,true,false,true,true,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 91737148661)^((91737148661-1)/2) ≠ 1 :=
      @power_ne_one 91737148661 2 ((91737148661-1)/2) [false,true,false,true,true,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 91737148661)^((91737148661-1)/5) ≠ 1 :=
      @power_ne_one 91737148661 2 ((91737148661-1)/5) [false,false,true,false,false,true,true,false,true,true,true,true,false,false,false,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 91737148661)^((91737148661-1)/31) ≠ 1 :=
      @power_ne_one 91737148661 2 ((91737148661-1)/31) [false,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,false,true,false,false,false,true,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h147963143 : (2 : ZMod 91737148661)^((91737148661-1)/147963143) ≠ 1 :=
      @power_ne_one 91737148661 2 ((91737148661-1)/147963143) [false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime31,h31,prime147963143,h147963143,True.intro⟩

theorem prime97204177267 : Nat.Prime 97204177267 := by
  apply prime_of_checked 97204177267 2 [2,3,7,43,53822911] (by decide +kernel)
  · exact @power_one 97204177267 2 (97204177267-1) [false,true,false,false,true,true,true,false,true,false,false,true,false,false,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 97204177267)^((97204177267-1)/2) ≠ 1 :=
      @power_ne_one 97204177267 2 ((97204177267-1)/2) [true,false,false,true,true,true,false,true,false,false,true,false,false,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 97204177267)^((97204177267-1)/3) ≠ 1 :=
      @power_ne_one 97204177267 2 ((97204177267-1)/3) [false,true,true,false,false,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 97204177267)^((97204177267-1)/7) ≠ 1 :=
      @power_ne_one 97204177267 2 ((97204177267-1)/7) [false,true,true,true,true,true,true,false,false,true,false,true,false,false,true,false,false,false,false,false,true,true,false,true,true,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 97204177267)^((97204177267-1)/43) ≠ 1 :=
      @power_ne_one 97204177267 2 ((97204177267-1)/43) [false,true,true,false,true,false,true,false,true,false,false,false,true,true,true,false,true,false,true,true,true,true,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53822911 : (2 : ZMod 97204177267)^((97204177267-1)/53822911) ≠ 1 :=
      @power_ne_one 97204177267 2 ((97204177267-1)/53822911) [false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime43,h43,prime53822911,h53822911,True.intro⟩

theorem prime130157987039 : Nat.Prime 130157987039 := by
  apply prime_of_checked 130157987039 11 [2,439,6547,22643] (by decide +kernel)
  · exact @power_one 130157987039 11 (130157987039-1) [false,true,true,true,true,false,true,true,false,false,true,false,false,false,true,false,true,false,true,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 130157987039)^((130157987039-1)/2) ≠ 1 :=
      @power_ne_one 130157987039 11 ((130157987039-1)/2) [true,true,true,true,false,true,true,false,false,true,false,false,false,true,false,true,false,true,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h439 : (11 : ZMod 130157987039)^((130157987039-1)/439) ≠ 1 :=
      @power_ne_one 130157987039 11 ((130157987039-1)/439) [false,true,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6547 : (11 : ZMod 130157987039)^((130157987039-1)/6547) ≠ 1 :=
      @power_ne_one 130157987039 11 ((130157987039-1)/6547) [false,true,false,true,false,true,true,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h22643 : (11 : ZMod 130157987039)^((130157987039-1)/22643) ≠ 1 :=
      @power_ne_one 130157987039 11 ((130157987039-1)/22643) [false,true,false,true,false,true,false,false,false,true,true,false,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime439,h439,prime6547,h6547,prime22643,h22643,True.intro⟩

theorem prime141923053127 : Nat.Prime 141923053127 := by
  apply prime_of_checked 141923053127 5 [2,281,252532123] (by decide +kernel)
  · exact @power_one 141923053127 5 (141923053127-1) [false,true,true,false,false,false,true,false,false,true,true,true,false,true,true,true,true,false,true,false,false,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 141923053127)^((141923053127-1)/2) ≠ 1 :=
      @power_ne_one 141923053127 5 ((141923053127-1)/2) [true,true,false,false,false,true,false,false,true,true,true,false,true,true,true,true,false,true,false,false,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h281 : (5 : ZMod 141923053127)^((141923053127-1)/281) ≠ 1 :=
      @power_ne_one 141923053127 5 ((141923053127-1)/281) [false,true,true,false,true,true,false,false,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h252532123 : (5 : ZMod 141923053127)^((141923053127-1)/252532123) ≠ 1 :=
      @power_ne_one 141923053127 5 ((141923053127-1)/252532123) [false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime281,h281,prime252532123,h252532123,True.intro⟩

theorem prime144460773763 : Nat.Prime 144460773763 := by
  apply prime_of_checked 144460773763 3 [2,3,24076795627] (by decide +kernel)
  · exact @power_one 144460773763 3 (144460773763-1) [false,true,false,false,false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,false,false,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 144460773763)^((144460773763-1)/2) ≠ 1 :=
      @power_ne_one 144460773763 3 ((144460773763-1)/2) [true,false,false,false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,false,false,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 144460773763)^((144460773763-1)/3) ≠ 1 :=
      @power_ne_one 144460773763 3 ((144460773763-1)/3) [false,true,true,false,true,false,true,true,true,false,true,true,true,true,true,false,true,false,true,true,false,true,false,false,false,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h24076795627 : (3 : ZMod 144460773763)^((144460773763-1)/24076795627) ≠ 1 :=
      @power_ne_one 144460773763 3 ((144460773763-1)/24076795627) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime24076795627,h24076795627,True.intro⟩

theorem prime144888565321 : Nat.Prime 144888565321 := by
  apply prime_of_checked 144888565321 13 [2,2,2,3,3,3,3,3,5,23,648097] (by decide +kernel)
  · exact @power_one 144888565321 13 (144888565321-1) [false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 144888565321)^((144888565321-1)/2) ≠ 1 :=
      @power_ne_one 144888565321 13 ((144888565321-1)/2) [false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 144888565321)^((144888565321-1)/3) ≠ 1 :=
      @power_ne_one 144888565321 13 ((144888565321-1)/3) [false,false,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 144888565321)^((144888565321-1)/5) ≠ 1 :=
      @power_ne_one 144888565321 13 ((144888565321-1)/5) [false,false,false,true,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (13 : ZMod 144888565321)^((144888565321-1)/23) ≠ 1 :=
      @power_ne_one 144888565321 13 ((144888565321-1)/23) [false,false,false,true,true,true,true,true,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h648097 : (13 : ZMod 144888565321)^((144888565321-1)/648097) ≠ 1 :=
      @power_ne_one 144888565321 13 ((144888565321-1)/648097) [false,false,false,true,false,false,true,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime23,h23,prime648097,h648097,True.intro⟩

theorem prime144894250489 : Nat.Prime 144894250489 := by
  apply prime_of_checked 144894250489 11 [2,2,2,3,13,37,103,233,523] (by decide +kernel)
  · exact @power_one 144894250489 11 (144894250489-1) [false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,true,false,true,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 144894250489)^((144894250489-1)/2) ≠ 1 :=
      @power_ne_one 144894250489 11 ((144894250489-1)/2) [false,false,true,true,true,true,true,true,false,true,true,false,false,true,true,false,true,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 144894250489)^((144894250489-1)/3) ≠ 1 :=
      @power_ne_one 144894250489 11 ((144894250489-1)/3) [false,false,false,true,false,true,false,true,false,false,true,false,false,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (11 : ZMod 144894250489)^((144894250489-1)/13) ≠ 1 :=
      @power_ne_one 144894250489 11 ((144894250489-1)/13) [false,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (11 : ZMod 144894250489)^((144894250489-1)/37) ≠ 1 :=
      @power_ne_one 144894250489 11 ((144894250489-1)/37) [false,false,false,true,true,false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (11 : ZMod 144894250489)^((144894250489-1)/103) ≠ 1 :=
      @power_ne_one 144894250489 11 ((144894250489-1)/103) [false,false,false,true,false,false,true,false,true,true,true,false,false,true,false,false,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h233 : (11 : ZMod 144894250489)^((144894250489-1)/233) ≠ 1 :=
      @power_ne_one 144894250489 11 ((144894250489-1)/233) [false,false,false,true,true,true,false,false,true,true,false,false,false,true,true,true,false,false,false,false,true,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h523 : (11 : ZMod 144894250489)^((144894250489-1)/523) ≠ 1 :=
      @power_ne_one 144894250489 11 ((144894250489-1)/523) [false,false,false,true,false,true,true,true,false,false,true,true,true,false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime37,h37,prime103,h103,prime233,h233,prime523,h523,True.intro⟩

theorem prime144894250513 : Nat.Prime 144894250513 := by
  apply prime_of_checked 144894250513 10 [2,2,2,2,3,3,11,827,110609] (by decide +kernel)
  · exact @power_one 144894250513 10 (144894250513-1) [false,false,false,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 144894250513)^((144894250513-1)/2) ≠ 1 :=
      @power_ne_one 144894250513 10 ((144894250513-1)/2) [false,false,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 144894250513)^((144894250513-1)/3) ≠ 1 :=
      @power_ne_one 144894250513 10 ((144894250513-1)/3) [false,false,false,false,true,true,false,true,false,false,true,false,false,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 144894250513)^((144894250513-1)/11) ≠ 1 :=
      @power_ne_one 144894250513 10 ((144894250513-1)/11) [false,false,false,false,true,true,false,false,false,false,true,false,false,true,true,true,true,true,true,true,true,false,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h827 : (10 : ZMod 144894250513)^((144894250513-1)/827) ≠ 1 :=
      @power_ne_one 144894250513 10 ((144894250513-1)/827) [false,false,false,false,true,true,false,false,true,false,false,true,false,true,true,false,true,false,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h110609 : (10 : ZMod 144894250513)^((144894250513-1)/110609) ≠ 1 :=
      @power_ne_one 144894250513 10 ((144894250513-1)/110609) [false,false,false,false,true,false,false,false,true,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime827,h827,prime110609,h110609,True.intro⟩

theorem prime144894267823 : Nat.Prime 144894267823 := by
  apply prime_of_checked 144894267823 3 [2,3,24149044637] (by decide +kernel)
  · exact @power_one 144894267823 3 (144894267823-1) [false,true,true,true,false,true,false,true,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 144894267823)^((144894267823-1)/2) ≠ 1 :=
      @power_ne_one 144894267823 3 ((144894267823-1)/2) [true,true,true,false,true,false,true,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 144894267823)^((144894267823-1)/3) ≠ 1 :=
      @power_ne_one 144894267823 3 ((144894267823-1)/3) [false,true,false,true,true,true,false,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h24149044637 : (3 : ZMod 144894267823)^((144894267823-1)/24149044637) ≠ 1 :=
      @power_ne_one 144894267823 3 ((144894267823-1)/24149044637) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime24149044637,h24149044637,True.intro⟩

theorem prime144894268111 : Nat.Prime 144894268111 := by
  apply prime_of_checked 144894268111 15 [2,3,5,1129,4277953] (by decide +kernel)
  · exact @power_one 144894268111 15 (144894268111-1) [false,true,true,true,false,false,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (15 : ZMod 144894268111)^((144894268111-1)/2) ≠ 1 :=
      @power_ne_one 144894268111 15 ((144894268111-1)/2) [true,true,true,false,false,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 144894268111)^((144894268111-1)/3) ≠ 1 :=
      @power_ne_one 144894268111 15 ((144894268111-1)/3) [false,true,false,true,true,false,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (15 : ZMod 144894268111)^((144894268111-1)/5) ≠ 1 :=
      @power_ne_one 144894268111 15 ((144894268111-1)/5) [false,true,true,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,true,true,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1129 : (15 : ZMod 144894268111)^((144894268111-1)/1129) ≠ 1 :=
      @power_ne_one 144894268111 15 ((144894268111-1)/1129) [false,true,true,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4277953 : (15 : ZMod 144894268111)^((144894268111-1)/4277953) ≠ 1 :=
      @power_ne_one 144894268111 15 ((144894268111-1)/4277953) [false,true,true,true,false,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime1129,h1129,prime4277953,h4277953,True.intro⟩

theorem prime144894268153 : Nat.Prime 144894268153 := by
  apply prime_of_checked 144894268153 5 [2,2,2,3,3,3,239,557,5039] (by decide +kernel)
  · exact @power_one 144894268153 5 (144894268153-1) [false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 144894268153)^((144894268153-1)/2) ≠ 1 :=
      @power_ne_one 144894268153 5 ((144894268153-1)/2) [false,false,true,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 144894268153)^((144894268153-1)/3) ≠ 1 :=
      @power_ne_one 144894268153 5 ((144894268153-1)/3) [false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h239 : (5 : ZMod 144894268153)^((144894268153-1)/239) ≠ 1 :=
      @power_ne_one 144894268153 5 ((144894268153-1)/239) [false,false,false,true,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h557 : (5 : ZMod 144894268153)^((144894268153-1)/557) ≠ 1 :=
      @power_ne_one 144894268153 5 ((144894268153-1)/557) [false,false,false,true,true,false,true,true,true,false,false,false,true,false,true,false,true,false,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5039 : (5 : ZMod 144894268153)^((144894268153-1)/5039) ≠ 1 :=
      @power_ne_one 144894268153 5 ((144894268153-1)/5039) [false,false,false,true,false,false,false,true,false,true,false,false,false,false,true,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime239,h239,prime557,h557,prime5039,h5039,True.intro⟩

theorem prime148373027401 : Nat.Prime 148373027401 := by
  apply prime_of_checked 148373027401 37 [2,2,2,3,5,5,13,19022183] (by decide +kernel)
  · exact @power_one 148373027401 37 (148373027401-1) [false,false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,false,true,true,true,false,true,true,true,false,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (37 : ZMod 148373027401)^((148373027401-1)/2) ≠ 1 :=
      @power_ne_one 148373027401 37 ((148373027401-1)/2) [false,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,false,false,true,true,true,false,true,true,true,false,true,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (37 : ZMod 148373027401)^((148373027401-1)/3) ≠ 1 :=
      @power_ne_one 148373027401 37 ((148373027401-1)/3) [false,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (37 : ZMod 148373027401)^((148373027401-1)/5) ≠ 1 :=
      @power_ne_one 148373027401 37 ((148373027401-1)/5) [false,false,false,true,false,true,false,true,true,true,false,true,false,false,false,true,false,true,true,true,true,true,false,true,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (37 : ZMod 148373027401)^((148373027401-1)/13) ≠ 1 :=
      @power_ne_one 148373027401 37 ((148373027401-1)/13) [false,false,false,true,false,true,true,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19022183 : (37 : ZMod 148373027401)^((148373027401-1)/19022183) ≠ 1 :=
      @power_ne_one 148373027401 37 ((148373027401-1)/19022183) [false,false,false,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime13,h13,prime19022183,h19022183,True.intro⟩

theorem prime150523017677 : Nat.Prime 150523017677 := by
  apply prime_of_checked 150523017677 2 [2,2,37630754419] (by decide +kernel)
  · exact @power_one 150523017677 2 (150523017677-1) [false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 150523017677)^((150523017677-1)/2) ≠ 1 :=
      @power_ne_one 150523017677 2 ((150523017677-1)/2) [false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37630754419 : (2 : ZMod 150523017677)^((150523017677-1)/37630754419) ≠ 1 :=
      @power_ne_one 150523017677 2 ((150523017677-1)/37630754419) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime37630754419,h37630754419,True.intro⟩

theorem prime150523018829 : Nat.Prime 150523018829 := by
  apply prime_of_checked 150523018829 2 [2,2,7,13,413524777] (by decide +kernel)
  · exact @power_one 150523018829 2 (150523018829-1) [false,false,true,true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 150523018829)^((150523018829-1)/2) ≠ 1 :=
      @power_ne_one 150523018829 2 ((150523018829-1)/2) [false,true,true,false,false,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 150523018829)^((150523018829-1)/7) ≠ 1 :=
      @power_ne_one 150523018829 2 ((150523018829-1)/7) [false,false,true,false,true,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 150523018829)^((150523018829-1)/13) ≠ 1 :=
      @power_ne_one 150523018829 2 ((150523018829-1)/13) [false,false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h413524777 : (2 : ZMod 150523018829)^((150523018829-1)/413524777) ≠ 1 :=
      @power_ne_one 150523018829 2 ((150523018829-1)/413524777) [false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime13,h13,prime413524777,h413524777,True.intro⟩

theorem prime163108313689 : Nat.Prime 163108313689 := by
  apply prime_of_checked 163108313689 7 [2,2,2,3,47819,142123] (by decide +kernel)
  · exact @power_one 163108313689 7 (163108313689-1) [false,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 163108313689)^((163108313689-1)/2) ≠ 1 :=
      @power_ne_one 163108313689 7 ((163108313689-1)/2) [false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 163108313689)^((163108313689-1)/3) ≠ 1 :=
      @power_ne_one 163108313689 7 ((163108313689-1)/3) [false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47819 : (7 : ZMod 163108313689)^((163108313689-1)/47819) ≠ 1 :=
      @power_ne_one 163108313689 7 ((163108313689-1)/47819) [false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h142123 : (7 : ZMod 163108313689)^((163108313689-1)/142123) ≠ 1 :=
      @power_ne_one 163108313689 7 ((163108313689-1)/142123) [false,false,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime47819,h47819,prime142123,h142123,True.intro⟩

theorem prime163109287417 : Nat.Prime 163109287417 := by
  apply prime_of_checked 163109287417 7 [2,2,2,3,257,26444437] (by decide +kernel)
  · exact @power_one 163109287417 7 (163109287417-1) [false,false,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false,true,false,false,true,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 163109287417)^((163109287417-1)/2) ≠ 1 :=
      @power_ne_one 163109287417 7 ((163109287417-1)/2) [false,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false,true,false,false,true,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 163109287417)^((163109287417-1)/3) ≠ 1 :=
      @power_ne_one 163109287417 7 ((163109287417-1)/3) [false,false,false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h257 : (7 : ZMod 163109287417)^((163109287417-1)/257) ≠ 1 :=
      @power_ne_one 163109287417 7 ((163109287417-1)/257) [false,false,false,true,true,true,true,true,true,false,true,true,true,true,false,false,false,false,true,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h26444437 : (7 : ZMod 163109287417)^((163109287417-1)/26444437) ≠ 1 :=
      @power_ne_one 163109287417 7 ((163109287417-1)/26444437) [false,false,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime257,h257,prime26444437,h26444437,True.intro⟩

theorem prime168470124203 : Nat.Prime 168470124203 := by
  apply prime_of_checked 168470124203 2 [2,17,643,7706071] (by decide +kernel)
  · exact @power_one 168470124203 2 (168470124203-1) [false,true,false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 168470124203)^((168470124203-1)/2) ≠ 1 :=
      @power_ne_one 168470124203 2 ((168470124203-1)/2) [true,false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 168470124203)^((168470124203-1)/17) ≠ 1 :=
      @power_ne_one 168470124203 2 ((168470124203-1)/17) [false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h643 : (2 : ZMod 168470124203)^((168470124203-1)/643) ≠ 1 :=
      @power_ne_one 168470124203 2 ((168470124203-1)/643) [false,true,true,true,false,false,false,true,false,true,true,false,false,true,true,true,true,false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7706071 : (2 : ZMod 168470124203)^((168470124203-1)/7706071) ≠ 1 :=
      @power_ne_one 168470124203 2 ((168470124203-1)/7706071) [false,true,true,false,false,true,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime643,h643,prime7706071,h7706071,True.intro⟩

theorem prime168674792497 : Nat.Prime 168674792497 := by
  apply prime_of_checked 168674792497 5 [2,2,2,2,3,7,7,71715473] (by decide +kernel)
  · exact @power_one 168674792497 5 (168674792497-1) [false,false,false,false,true,true,false,false,false,false,true,false,true,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 168674792497)^((168674792497-1)/2) ≠ 1 :=
      @power_ne_one 168674792497 5 ((168674792497-1)/2) [false,false,false,true,true,false,false,false,false,true,false,true,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 168674792497)^((168674792497-1)/3) ≠ 1 :=
      @power_ne_one 168674792497 5 ((168674792497-1)/3) [false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,true,false,false,false,true,false,true,true,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 168674792497)^((168674792497-1)/7) ≠ 1 :=
      @power_ne_one 168674792497 5 ((168674792497-1)/7) [false,false,false,false,true,false,true,false,false,true,true,true,true,false,true,true,true,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h71715473 : (5 : ZMod 168674792497)^((168674792497-1)/71715473) ≠ 1 :=
      @power_ne_one 168674792497 5 ((168674792497-1)/71715473) [false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime71715473,h71715473,True.intro⟩

theorem prime168738027529 : Nat.Prime 168738027529 := by
  apply prime_of_checked 168738027529 37 [2,2,2,3,7,29671,33851] (by decide +kernel)
  · exact @power_one 168738027529 37 (168738027529-1) [false,false,false,true,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (37 : ZMod 168738027529)^((168738027529-1)/2) ≠ 1 :=
      @power_ne_one 168738027529 37 ((168738027529-1)/2) [false,false,true,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (37 : ZMod 168738027529)^((168738027529-1)/3) ≠ 1 :=
      @power_ne_one 168738027529 37 ((168738027529-1)/3) [false,false,false,true,true,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,false,true,false,false,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (37 : ZMod 168738027529)^((168738027529-1)/7) ≠ 1 :=
      @power_ne_one 168738027529 37 ((168738027529-1)/7) [false,false,false,true,true,true,false,true,true,false,true,false,true,true,false,true,true,true,false,true,false,false,true,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29671 : (37 : ZMod 168738027529)^((168738027529-1)/29671) ≠ 1 :=
      @power_ne_one 168738027529 37 ((168738027529-1)/29671) [false,false,false,true,true,true,false,true,false,true,true,false,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h33851 : (37 : ZMod 168738027529)^((168738027529-1)/33851) ≠ 1 :=
      @power_ne_one 168738027529 37 ((168738027529-1)/33851) [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime29671,h29671,prime33851,h33851,True.intro⟩

theorem prime168738037873 : Nat.Prime 168738037873 := by
  apply prime_of_checked 168738037873 5 [2,2,2,2,3,31,5839,19421] (by decide +kernel)
  · exact @power_one 168738037873 5 (168738037873-1) [false,false,false,false,true,true,true,false,false,false,false,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 168738037873)^((168738037873-1)/2) ≠ 1 :=
      @power_ne_one 168738037873 5 ((168738037873-1)/2) [false,false,false,true,true,true,false,false,false,false,false,false,true,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 168738037873)^((168738037873-1)/3) ≠ 1 :=
      @power_ne_one 168738037873 5 ((168738037873-1)/3) [false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 168738037873)^((168738037873-1)/31) ≠ 1 :=
      @power_ne_one 168738037873 5 ((168738037873-1)/31) [false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,true,true,true,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5839 : (5 : ZMod 168738037873)^((168738037873-1)/5839) ≠ 1 :=
      @power_ne_one 168738037873 5 ((168738037873-1)/5839) [false,false,false,false,true,false,false,true,false,false,true,false,true,true,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19421 : (5 : ZMod 168738037873)^((168738037873-1)/19421) ≠ 1 :=
      @power_ne_one 168738037873 5 ((168738037873-1)/19421) [false,false,false,false,true,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime31,h31,prime5839,h5839,prime19421,h19421,True.intro⟩

theorem prime170768214983 : Nat.Prime 170768214983 := by
  apply prime_of_checked 170768214983 5 [2,107,269,409,7253] (by decide +kernel)
  · exact @power_one 170768214983 5 (170768214983-1) [false,true,true,false,false,false,true,true,true,true,false,true,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 170768214983)^((170768214983-1)/2) ≠ 1 :=
      @power_ne_one 170768214983 5 ((170768214983-1)/2) [true,true,false,false,false,true,true,true,true,false,true,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (5 : ZMod 170768214983)^((170768214983-1)/107) ≠ 1 :=
      @power_ne_one 170768214983 5 ((170768214983-1)/107) [false,true,false,false,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h269 : (5 : ZMod 170768214983)^((170768214983-1)/269) ≠ 1 :=
      @power_ne_one 170768214983 5 ((170768214983-1)/269) [false,true,true,true,true,false,true,false,true,false,true,true,false,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h409 : (5 : ZMod 170768214983)^((170768214983-1)/409) ≠ 1 :=
      @power_ne_one 170768214983 5 ((170768214983-1)/409) [false,true,true,false,true,true,false,true,true,false,false,false,true,true,true,true,false,true,false,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7253 : (5 : ZMod 170768214983)^((170768214983-1)/7253) ≠ 1 :=
      @power_ne_one 170768214983 5 ((170768214983-1)/7253) [false,true,true,true,false,true,false,true,false,true,false,false,false,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime107,h107,prime269,h269,prime409,h409,prime7253,h7253,True.intro⟩

theorem prime170887657823 : Nat.Prime 170887657823 := by
  apply prime_of_checked 170887657823 5 [2,7,17,103,251,27773] (by decide +kernel)
  · exact @power_one 170887657823 5 (170887657823-1) [false,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 170887657823)^((170887657823-1)/2) ≠ 1 :=
      @power_ne_one 170887657823 5 ((170887657823-1)/2) [true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 170887657823)^((170887657823-1)/7) ≠ 1 :=
      @power_ne_one 170887657823 5 ((170887657823-1)/7) [false,true,false,false,true,true,false,false,false,false,false,true,false,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 170887657823)^((170887657823-1)/17) ≠ 1 :=
      @power_ne_one 170887657823 5 ((170887657823-1)/17) [false,true,true,true,true,true,true,false,true,false,false,false,false,true,false,true,false,false,false,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (5 : ZMod 170887657823)^((170887657823-1)/103) ≠ 1 :=
      @power_ne_one 170887657823 5 ((170887657823-1)/103) [false,true,false,false,true,true,true,true,false,false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h251 : (5 : ZMod 170887657823)^((170887657823-1)/251) ≠ 1 :=
      @power_ne_one 170887657823 5 ((170887657823-1)/251) [false,true,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,true,false,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h27773 : (5 : ZMod 170887657823)^((170887657823-1)/27773) ≠ 1 :=
      @power_ne_one 170887657823 5 ((170887657823-1)/27773) [false,true,true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime17,h17,prime103,h103,prime251,h251,prime27773,h27773,True.intro⟩

theorem prime170888028743 : Nat.Prime 170888028743 := by
  apply prime_of_checked 170888028743 5 [2,85444014371] (by decide +kernel)
  · exact @power_one 170888028743 5 (170888028743-1) [false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 170888028743)^((170888028743-1)/2) ≠ 1 :=
      @power_ne_one 170888028743 5 ((170888028743-1)/2) [true,true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h85444014371 : (5 : ZMod 170888028743)^((170888028743-1)/85444014371) ≠ 1 :=
      @power_ne_one 170888028743 5 ((170888028743-1)/85444014371) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime85444014371,h85444014371,True.intro⟩

theorem prime175575741967 : Nat.Prime 175575741967 := by
  apply prime_of_checked 175575741967 3 [2,3,3,3,433,7509013] (by decide +kernel)
  · exact @power_one 175575741967 3 (175575741967-1) [false,true,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true,false,false,false,false,true,false,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 175575741967)^((175575741967-1)/2) ≠ 1 :=
      @power_ne_one 175575741967 3 ((175575741967-1)/2) [true,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true,false,false,false,false,true,false,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 175575741967)^((175575741967-1)/3) ≠ 1 :=
      @power_ne_one 175575741967 3 ((175575741967-1)/3) [false,true,false,true,true,false,true,false,true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h433 : (3 : ZMod 175575741967)^((175575741967-1)/433) ≠ 1 :=
      @power_ne_one 175575741967 3 ((175575741967-1)/433) [false,true,true,true,false,true,true,false,false,false,true,true,true,true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7509013 : (3 : ZMod 175575741967)^((175575741967-1)/7509013) ≠ 1 :=
      @power_ne_one 175575741967 3 ((175575741967-1)/7509013) [false,true,true,false,true,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime433,h433,prime7509013,h7509013,True.intro⟩

end A154258.ThreePrime428339
