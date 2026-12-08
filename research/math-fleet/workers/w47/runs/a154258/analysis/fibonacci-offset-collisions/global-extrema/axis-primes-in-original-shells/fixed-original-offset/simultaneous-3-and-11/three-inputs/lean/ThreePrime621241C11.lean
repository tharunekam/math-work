import Mathlib
import ThreePrime621241C10
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime621241
open A154258.KernelPratt

theorem prime384104068177 : Nat.Prime 384104068177 := by
  apply prime_of_checked 384104068177 5 [2,2,2,2,3,101,823,96269] (by decide +kernel)
  · exact @power_one 384104068177 5 (384104068177-1) [false,false,false,false,true,false,true,false,false,false,true,false,true,true,true,true,false,true,false,false,false,true,true,false,false,true,true,true,false,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 384104068177)^((384104068177-1)/2) ≠ 1 :=
      @power_ne_one 384104068177 5 ((384104068177-1)/2) [false,false,false,true,false,true,false,false,false,true,false,true,true,true,true,false,true,false,false,false,true,true,false,false,true,true,true,false,true,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 384104068177)^((384104068177-1)/3) ≠ 1 :=
      @power_ne_one 384104068177 5 ((384104068177-1)/3) [false,false,false,false,true,true,true,false,true,false,false,false,true,false,true,false,false,true,true,false,true,true,true,false,true,true,true,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (5 : ZMod 384104068177)^((384104068177-1)/101) ≠ 1 :=
      @power_ne_one 384104068177 5 ((384104068177-1)/101) [false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h823 : (5 : ZMod 384104068177)^((384104068177-1)/823) ≠ 1 :=
      @power_ne_one 384104068177 5 ((384104068177-1)/823) [false,false,false,false,true,true,false,false,false,true,true,false,true,true,true,false,true,false,false,false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h96269 : (5 : ZMod 384104068177)^((384104068177-1)/96269) ≠ 1 :=
      @power_ne_one 384104068177 5 ((384104068177-1)/96269) [false,false,false,false,true,false,false,true,true,false,false,false,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime101,h101,prime823,h823,prime96269,h96269,True.intro⟩

theorem prime384759711697 : Nat.Prime 384759711697 := by
  apply prime_of_checked 384759711697 10 [2,2,2,2,3,43,43,101,42923] (by decide +kernel)
  · exact @power_one 384759711697 10 (384759711697-1) [false,false,false,false,true,false,true,true,true,true,true,false,false,false,true,false,true,true,true,false,true,true,true,false,true,false,true,false,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 384759711697)^((384759711697-1)/2) ≠ 1 :=
      @power_ne_one 384759711697 10 ((384759711697-1)/2) [false,false,false,true,false,true,true,true,true,true,false,false,false,true,false,true,true,true,false,true,true,true,false,true,false,true,false,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 384759711697)^((384759711697-1)/3) ≠ 1 :=
      @power_ne_one 384759711697 10 ((384759711697-1)/3) [false,false,false,false,true,true,true,true,true,true,true,false,true,false,false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (10 : ZMod 384759711697)^((384759711697-1)/43) ≠ 1 :=
      @power_ne_one 384759711697 10 ((384759711697-1)/43) [false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (10 : ZMod 384759711697)^((384759711697-1)/101) ≠ 1 :=
      @power_ne_one 384759711697 10 ((384759711697-1)/101) [false,false,false,false,true,false,false,true,true,true,false,false,false,true,true,false,false,false,false,false,true,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h42923 : (10 : ZMod 384759711697)^((384759711697-1)/42923) ≠ 1 :=
      @power_ne_one 384759711697 10 ((384759711697-1)/42923) [false,false,false,false,true,true,true,false,true,true,true,false,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime43,h43,prime43,h43,prime101,h101,prime42923,h42923,True.intro⟩

theorem prime384804502769 : Nat.Prime 384804502769 := by
  apply prime_of_checked 384804502769 3 [2,2,2,2,7,181,1123,16903] (by decide +kernel)
  · exact @power_one 384804502769 3 (384804502769-1) [false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 384804502769)^((384804502769-1)/2) ≠ 1 :=
      @power_ne_one 384804502769 3 ((384804502769-1)/2) [false,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 384804502769)^((384804502769-1)/7) ≠ 1 :=
      @power_ne_one 384804502769 3 ((384804502769-1)/7) [false,false,false,false,true,false,false,true,true,true,true,true,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h181 : (3 : ZMod 384804502769)^((384804502769-1)/181) ≠ 1 :=
      @power_ne_one 384804502769 3 ((384804502769-1)/181) [false,false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1123 : (3 : ZMod 384804502769)^((384804502769-1)/1123) ≠ 1 :=
      @power_ne_one 384804502769 3 ((384804502769-1)/1123) [false,false,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h16903 : (3 : ZMod 384804502769)^((384804502769-1)/16903) ≠ 1 :=
      @power_ne_one 384804502769 3 ((384804502769-1)/16903) [false,false,false,false,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime181,h181,prime1123,h1123,prime16903,h16903,True.intro⟩

theorem prime385238970203 : Nat.Prime 385238970203 := by
  apply prime_of_checked 385238970203 2 [2,55829,3450169] (by decide +kernel)
  · exact @power_one 385238970203 2 (385238970203-1) [false,true,false,true,true,false,true,false,true,true,true,true,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385238970203)^((385238970203-1)/2) ≠ 1 :=
      @power_ne_one 385238970203 2 ((385238970203-1)/2) [true,false,true,true,false,true,false,true,true,true,true,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h55829 : (2 : ZMod 385238970203)^((385238970203-1)/55829) ≠ 1 :=
      @power_ne_one 385238970203 2 ((385238970203-1)/55829) [false,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3450169 : (2 : ZMod 385238970203)^((385238970203-1)/3450169) ≠ 1 :=
      @power_ne_one 385238970203 2 ((385238970203-1)/3450169) [false,true,false,true,false,true,false,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime55829,h55829,prime3450169,h3450169,True.intro⟩

theorem prime385506513547 : Nat.Prime 385506513547 := by
  apply prime_of_checked 385506513547 2 [2,3,7,11,17,2459,19961] (by decide +kernel)
  · exact @power_one 385506513547 2 (385506513547-1) [false,true,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385506513547)^((385506513547-1)/2) ≠ 1 :=
      @power_ne_one 385506513547 2 ((385506513547-1)/2) [true,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 385506513547)^((385506513547-1)/3) ≠ 1 :=
      @power_ne_one 385506513547 2 ((385506513547-1)/3) [false,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true,true,true,false,false,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 385506513547)^((385506513547-1)/7) ≠ 1 :=
      @power_ne_one 385506513547 2 ((385506513547-1)/7) [false,true,true,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 385506513547)^((385506513547-1)/11) ≠ 1 :=
      @power_ne_one 385506513547 2 ((385506513547-1)/11) [false,true,true,true,true,false,true,true,true,true,false,true,true,true,false,false,false,false,false,true,false,true,true,true,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 385506513547)^((385506513547-1)/17) ≠ 1 :=
      @power_ne_one 385506513547 2 ((385506513547-1)/17) [false,true,false,true,false,true,true,true,true,true,false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2459 : (2 : ZMod 385506513547)^((385506513547-1)/2459) ≠ 1 :=
      @power_ne_one 385506513547 2 ((385506513547-1)/2459) [false,true,true,true,true,true,false,false,true,false,true,true,false,true,false,false,false,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19961 : (2 : ZMod 385506513547)^((385506513547-1)/19961) ≠ 1 :=
      @power_ne_one 385506513547 2 ((385506513547-1)/19961) [false,true,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime11,h11,prime17,h17,prime2459,h2459,prime19961,h19961,True.intro⟩

theorem prime385623176009 : Nat.Prime 385623176009 := by
  apply prime_of_checked 385623176009 3 [2,2,2,7,19,362427797] (by decide +kernel)
  · exact @power_one 385623176009 3 (385623176009-1) [false,false,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385623176009)^((385623176009-1)/2) ≠ 1 :=
      @power_ne_one 385623176009 3 ((385623176009-1)/2) [false,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 385623176009)^((385623176009-1)/7) ≠ 1 :=
      @power_ne_one 385623176009 3 ((385623176009-1)/7) [false,false,false,true,true,true,true,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,false,true,true,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 385623176009)^((385623176009-1)/19) ≠ 1 :=
      @power_ne_one 385623176009 3 ((385623176009-1)/19) [false,false,false,true,true,false,false,true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h362427797 : (3 : ZMod 385623176009)^((385623176009-1)/362427797) ≠ 1 :=
      @power_ne_one 385623176009 3 ((385623176009-1)/362427797) [false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime19,h19,prime362427797,h362427797,True.intro⟩

theorem prime385626689641 : Nat.Prime 385626689641 := by
  apply prime_of_checked 385626689641 23 [2,2,2,3,3,5,17,19,3316363] (by decide +kernel)
  · exact @power_one 385626689641 23 (385626689641-1) [false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (23 : ZMod 385626689641)^((385626689641-1)/2) ≠ 1 :=
      @power_ne_one 385626689641 23 ((385626689641-1)/2) [false,false,true,false,true,true,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (23 : ZMod 385626689641)^((385626689641-1)/3) ≠ 1 :=
      @power_ne_one 385626689641 23 ((385626689641-1)/3) [false,false,false,true,true,true,true,false,true,false,true,false,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (23 : ZMod 385626689641)^((385626689641-1)/5) ≠ 1 :=
      @power_ne_one 385626689641 23 ((385626689641-1)/5) [false,false,false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (23 : ZMod 385626689641)^((385626689641-1)/17) ≠ 1 :=
      @power_ne_one 385626689641 23 ((385626689641-1)/17) [false,false,false,true,false,true,true,true,true,false,false,false,true,true,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (23 : ZMod 385626689641)^((385626689641-1)/19) ≠ 1 :=
      @power_ne_one 385626689641 23 ((385626689641-1)/19) [false,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,true,true,true,true,false,true,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3316363 : (23 : ZMod 385626689641)^((385626689641-1)/3316363) ≠ 1 :=
      @power_ne_one 385626689641 23 ((385626689641-1)/3316363) [false,false,false,true,true,true,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime17,h17,prime19,h19,prime3316363,h3316363,True.intro⟩

theorem prime385626700427 : Nat.Prime 385626700427 := by
  apply prime_of_checked 385626700427 2 [2,11,17528486383] (by decide +kernel)
  · exact @power_one 385626700427 2 (385626700427-1) [false,true,false,true,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385626700427)^((385626700427-1)/2) ≠ 1 :=
      @power_ne_one 385626700427 2 ((385626700427-1)/2) [true,false,true,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 385626700427)^((385626700427-1)/11) ≠ 1 :=
      @power_ne_one 385626700427 2 ((385626700427-1)/11) [false,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17528486383 : (2 : ZMod 385626700427)^((385626700427-1)/17528486383) ≠ 1 :=
      @power_ne_one 385626700427 2 ((385626700427-1)/17528486383) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime17528486383,h17528486383,True.intro⟩

theorem prime385626700579 : Nat.Prime 385626700579 := by
  apply prime_of_checked 385626700579 3 [2,3,7,23,399199483] (by decide +kernel)
  · exact @power_one 385626700579 3 (385626700579-1) [false,true,false,false,false,true,false,false,true,true,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385626700579)^((385626700579-1)/2) ≠ 1 :=
      @power_ne_one 385626700579 3 ((385626700579-1)/2) [true,false,false,false,true,false,false,true,true,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 385626700579)^((385626700579-1)/3) ≠ 1 :=
      @power_ne_one 385626700579 3 ((385626700579-1)/3) [false,true,true,false,true,true,false,true,true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 385626700579)^((385626700579-1)/7) ≠ 1 :=
      @power_ne_one 385626700579 3 ((385626700579-1)/7) [false,true,true,true,false,false,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 385626700579)^((385626700579-1)/23) ≠ 1 :=
      @power_ne_one 385626700579 3 ((385626700579-1)/23) [false,true,true,true,false,true,false,false,true,false,false,false,false,true,false,true,false,true,false,true,true,false,true,false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h399199483 : (3 : ZMod 385626700579)^((385626700579-1)/399199483) ≠ 1 :=
      @power_ne_one 385626700579 3 ((385626700579-1)/399199483) [false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime23,h23,prime399199483,h399199483,True.intro⟩

theorem prime385672323667 : Nat.Prime 385672323667 := by
  apply prime_of_checked 385672323667 2 [2,3,7,83,277,399403] (by decide +kernel)
  · exact @power_one 385672323667 2 (385672323667-1) [false,true,false,false,true,false,true,false,false,true,false,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385672323667)^((385672323667-1)/2) ≠ 1 :=
      @power_ne_one 385672323667 2 ((385672323667-1)/2) [true,false,false,true,false,true,false,false,true,false,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 385672323667)^((385672323667-1)/3) ≠ 1 :=
      @power_ne_one 385672323667 2 ((385672323667-1)/3) [false,true,true,false,false,false,true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 385672323667)^((385672323667-1)/7) ≠ 1 :=
      @power_ne_one 385672323667 2 ((385672323667-1)/7) [false,true,true,true,true,false,false,true,false,true,false,false,true,true,true,true,false,true,false,true,true,true,true,true,true,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 385672323667)^((385672323667-1)/83) ≠ 1 :=
      @power_ne_one 385672323667 2 ((385672323667-1)/83) [false,true,true,false,false,true,false,false,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (2 : ZMod 385672323667)^((385672323667-1)/277) ≠ 1 :=
      @power_ne_one 385672323667 2 ((385672323667-1)/277) [false,true,false,true,false,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,true,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h399403 : (2 : ZMod 385672323667)^((385672323667-1)/399403) ≠ 1 :=
      @power_ne_one 385672323667 2 ((385672323667-1)/399403) [false,true,true,false,true,true,true,true,true,true,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime83,h83,prime277,h277,prime399403,h399403,True.intro⟩

theorem prime385672323683 : Nat.Prime 385672323683 := by
  apply prime_of_checked 385672323683 2 [2,192836161841] (by decide +kernel)
  · exact @power_one 385672323683 2 (385672323683-1) [false,true,false,false,false,true,true,false,false,true,false,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385672323683)^((385672323683-1)/2) ≠ 1 :=
      @power_ne_one 385672323683 2 ((385672323683-1)/2) [true,false,false,false,true,true,false,false,true,false,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h192836161841 : (2 : ZMod 385672323683)^((385672323683-1)/192836161841) ≠ 1 :=
      @power_ne_one 385672323683 2 ((385672323683-1)/192836161841) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime192836161841,h192836161841,True.intro⟩

theorem prime385774799939 : Nat.Prime 385774799939 := by
  apply prime_of_checked 385774799939 2 [2,11,1613,2087,5209] (by decide +kernel)
  · exact @power_one 385774799939 2 (385774799939-1) [false,true,false,false,false,false,true,false,false,false,true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385774799939)^((385774799939-1)/2) ≠ 1 :=
      @power_ne_one 385774799939 2 ((385774799939-1)/2) [true,false,false,false,false,true,false,false,false,true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 385774799939)^((385774799939-1)/11) ≠ 1 :=
      @power_ne_one 385774799939 2 ((385774799939-1)/11) [false,true,true,false,false,false,false,false,false,false,true,false,false,true,true,false,false,false,true,true,true,false,true,false,false,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1613 : (2 : ZMod 385774799939)^((385774799939-1)/1613) ≠ 1 :=
      @power_ne_one 385774799939 2 ((385774799939-1)/1613) [false,true,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2087 : (2 : ZMod 385774799939)^((385774799939-1)/2087) ≠ 1 :=
      @power_ne_one 385774799939 2 ((385774799939-1)/2087) [false,true,true,true,false,true,true,true,false,false,false,true,false,false,false,true,false,false,true,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5209 : (2 : ZMod 385774799939)^((385774799939-1)/5209) ≠ 1 :=
      @power_ne_one 385774799939 2 ((385774799939-1)/5209) [false,true,false,false,true,false,false,false,false,true,true,true,false,false,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime1613,h1613,prime2087,h2087,prime5209,h5209,True.intro⟩

theorem prime385796407351 : Nat.Prime 385796407351 := by
  apply prime_of_checked 385796407351 11 [2,3,5,5,97,26515217] (by decide +kernel)
  · exact @power_one 385796407351 11 (385796407351-1) [false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 385796407351)^((385796407351-1)/2) ≠ 1 :=
      @power_ne_one 385796407351 11 ((385796407351-1)/2) [true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 385796407351)^((385796407351-1)/3) ≠ 1 :=
      @power_ne_one 385796407351 11 ((385796407351-1)/3) [false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 385796407351)^((385796407351-1)/5) ≠ 1 :=
      @power_ne_one 385796407351 11 ((385796407351-1)/5) [false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,true,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (11 : ZMod 385796407351)^((385796407351-1)/97) ≠ 1 :=
      @power_ne_one 385796407351 11 ((385796407351-1)/97) [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,true,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h26515217 : (11 : ZMod 385796407351)^((385796407351-1)/26515217) ≠ 1 :=
      @power_ne_one 385796407351 11 ((385796407351-1)/26515217) [false,true,true,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime97,h97,prime26515217,h26515217,True.intro⟩

theorem prime385811337727 : Nat.Prime 385811337727 := by
  apply prime_of_checked 385811337727 3 [2,3,3,1723,12439909] (by decide +kernel)
  · exact @power_one 385811337727 3 (385811337727-1) [false,true,true,true,true,true,true,true,true,false,false,false,true,false,true,true,true,false,true,false,false,true,false,false,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385811337727)^((385811337727-1)/2) ≠ 1 :=
      @power_ne_one 385811337727 3 ((385811337727-1)/2) [true,true,true,true,true,true,true,true,false,false,false,true,false,true,true,true,false,true,false,false,true,false,false,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 385811337727)^((385811337727-1)/3) ≠ 1 :=
      @power_ne_one 385811337727 3 ((385811337727-1)/3) [false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true,false,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1723 : (3 : ZMod 385811337727)^((385811337727-1)/1723) ≠ 1 :=
      @power_ne_one 385811337727 3 ((385811337727-1)/1723) [false,true,false,true,true,false,false,false,true,false,false,true,true,true,false,true,false,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12439909 : (3 : ZMod 385811337727)^((385811337727-1)/12439909) ≠ 1 :=
      @power_ne_one 385811337727 3 ((385811337727-1)/12439909) [false,true,true,false,false,true,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime1723,h1723,prime12439909,h12439909,True.intro⟩

theorem prime385814862281 : Nat.Prime 385814862281 := by
  apply prime_of_checked 385814862281 3 [2,2,2,5,4567,2111971] (by decide +kernel)
  · exact @power_one 385814862281 3 (385814862281-1) [false,false,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385814862281)^((385814862281-1)/2) ≠ 1 :=
      @power_ne_one 385814862281 3 ((385814862281-1)/2) [false,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 385814862281)^((385814862281-1)/5) ≠ 1 :=
      @power_ne_one 385814862281 3 ((385814862281-1)/5) [false,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4567 : (3 : ZMod 385814862281)^((385814862281-1)/4567) ≠ 1 :=
      @power_ne_one 385814862281 3 ((385814862281-1)/4567) [false,false,false,true,true,true,true,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2111971 : (3 : ZMod 385814862281)^((385814862281-1)/2111971) ≠ 1 :=
      @power_ne_one 385814862281 3 ((385814862281-1)/2111971) [false,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime4567,h4567,prime2111971,h2111971,True.intro⟩

theorem prime385820443783 : Nat.Prime 385820443783 := by
  apply prime_of_checked 385820443783 5 [2,3,3,3,7144823033] (by decide +kernel)
  · exact @power_one 385820443783 5 (385820443783-1) [false,true,true,false,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 385820443783)^((385820443783-1)/2) ≠ 1 :=
      @power_ne_one 385820443783 5 ((385820443783-1)/2) [true,true,false,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 385820443783)^((385820443783-1)/3) ≠ 1 :=
      @power_ne_one 385820443783 5 ((385820443783-1)/3) [false,true,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7144823033 : (5 : ZMod 385820443783)^((385820443783-1)/7144823033) ≠ 1 :=
      @power_ne_one 385820443783 5 ((385820443783-1)/7144823033) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7144823033,h7144823033,True.intro⟩

theorem prime385820490151 : Nat.Prime 385820490151 := by
  apply prime_of_checked 385820490151 6 [2,3,3,5,5,17,50434051] (by decide +kernel)
  · exact @power_one 385820490151 6 (385820490151-1) [false,true,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 385820490151)^((385820490151-1)/2) ≠ 1 :=
      @power_ne_one 385820490151 6 ((385820490151-1)/2) [true,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 385820490151)^((385820490151-1)/3) ≠ 1 :=
      @power_ne_one 385820490151 6 ((385820490151-1)/3) [false,true,false,false,false,true,true,true,true,false,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 385820490151)^((385820490151-1)/5) ≠ 1 :=
      @power_ne_one 385820490151 6 ((385820490151-1)/5) [false,true,true,true,false,true,true,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 385820490151)^((385820490151-1)/17) ≠ 1 :=
      @power_ne_one 385820490151 6 ((385820490151-1)/17) [false,true,true,false,false,false,true,false,true,false,true,false,false,true,false,false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h50434051 : (6 : ZMod 385820490151)^((385820490151-1)/50434051) ≠ 1 :=
      @power_ne_one 385820490151 6 ((385820490151-1)/50434051) [false,true,false,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime5,h5,prime17,h17,prime50434051,h50434051,True.intro⟩

theorem prime385820563571 : Nat.Prime 385820563571 := by
  apply prime_of_checked 385820563571 2 [2,5,13,151,19654639] (by decide +kernel)
  · exact @power_one 385820563571 2 (385820563571-1) [false,true,false,false,true,true,true,false,false,false,false,true,true,false,false,true,false,true,false,false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385820563571)^((385820563571-1)/2) ≠ 1 :=
      @power_ne_one 385820563571 2 ((385820563571-1)/2) [true,false,false,true,true,true,false,false,false,false,true,true,false,false,true,false,true,false,false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 385820563571)^((385820563571-1)/5) ≠ 1 :=
      @power_ne_one 385820563571 2 ((385820563571-1)/5) [false,true,false,true,false,false,true,false,true,true,false,true,false,true,true,true,false,true,true,false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 385820563571)^((385820563571-1)/13) ≠ 1 :=
      @power_ne_one 385820563571 2 ((385820563571-1)/13) [false,true,false,true,true,true,false,true,true,true,false,true,false,false,false,false,false,true,false,true,true,true,true,true,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h151 : (2 : ZMod 385820563571)^((385820563571-1)/151) ≠ 1 :=
      @power_ne_one 385820563571 2 ((385820563571-1)/151) [false,true,true,true,true,false,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19654639 : (2 : ZMod 385820563571)^((385820563571-1)/19654639) ≠ 1 :=
      @power_ne_one 385820563571 2 ((385820563571-1)/19654639) [false,true,true,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime13,h13,prime151,h151,prime19654639,h19654639,True.intro⟩

theorem prime385820564959 : Nat.Prime 385820564959 := by
  apply prime_of_checked 385820564959 3 [2,3,3,3,317,397,56773] (by decide +kernel)
  · exact @power_one 385820564959 3 (385820564959-1) [false,true,true,true,true,false,true,true,true,false,true,true,true,false,false,true,false,true,false,false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385820564959)^((385820564959-1)/2) ≠ 1 :=
      @power_ne_one 385820564959 3 ((385820564959-1)/2) [true,true,true,true,false,true,true,true,false,true,true,true,false,false,true,false,true,false,false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 385820564959)^((385820564959-1)/3) ≠ 1 :=
      @power_ne_one 385820564959 3 ((385820564959-1)/3) [false,true,false,true,false,false,true,false,true,true,true,true,true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h317 : (3 : ZMod 385820564959)^((385820564959-1)/317) ≠ 1 :=
      @power_ne_one 385820564959 3 ((385820564959-1)/317) [false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h397 : (3 : ZMod 385820564959)^((385820564959-1)/397) ≠ 1 :=
      @power_ne_one 385820564959 3 ((385820564959-1)/397) [false,true,true,false,true,false,true,true,false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h56773 : (3 : ZMod 385820564959)^((385820564959-1)/56773) ≠ 1 :=
      @power_ne_one 385820564959 3 ((385820564959-1)/56773) [false,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime317,h317,prime397,h397,prime56773,h56773,True.intro⟩

theorem prime385838045933 : Nat.Prime 385838045933 := by
  apply prime_of_checked 385838045933 2 [2,2,73,1321363171] (by decide +kernel)
  · exact @power_one 385838045933 2 (385838045933-1) [false,false,true,true,false,true,true,true,false,true,false,true,true,false,true,false,true,false,true,true,true,true,false,true,true,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385838045933)^((385838045933-1)/2) ≠ 1 :=
      @power_ne_one 385838045933 2 ((385838045933-1)/2) [false,true,true,false,true,true,true,false,true,false,true,true,false,true,false,true,false,true,true,true,true,false,true,true,false,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 385838045933)^((385838045933-1)/73) ≠ 1 :=
      @power_ne_one 385838045933 2 ((385838045933-1)/73) [false,false,true,true,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1321363171 : (2 : ZMod 385838045933)^((385838045933-1)/1321363171) ≠ 1 :=
      @power_ne_one 385838045933 2 ((385838045933-1)/1321363171) [false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime73,h73,prime1321363171,h1321363171,True.intro⟩

theorem prime385874583713 : Nat.Prime 385874583713 := by
  apply prime_of_checked 385874583713 3 [2,2,2,2,2,29,415813129] (by decide +kernel)
  · exact @power_one 385874583713 3 (385874583713-1) [false,false,false,false,false,true,false,true,false,false,false,false,false,true,true,true,false,true,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385874583713)^((385874583713-1)/2) ≠ 1 :=
      @power_ne_one 385874583713 3 ((385874583713-1)/2) [false,false,false,false,true,false,true,false,false,false,false,false,true,true,true,false,true,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 385874583713)^((385874583713-1)/29) ≠ 1 :=
      @power_ne_one 385874583713 3 ((385874583713-1)/29) [false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h415813129 : (3 : ZMod 385874583713)^((385874583713-1)/415813129) ≠ 1 :=
      @power_ne_one 385874583713 3 ((385874583713-1)/415813129) [false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime29,h29,prime415813129,h415813129,True.intro⟩

theorem prime385877131097 : Nat.Prime 385877131097 := by
  apply prime_of_checked 385877131097 3 [2,2,2,107,443,911,1117] (by decide +kernel)
  · exact @power_one 385877131097 3 (385877131097-1) [false,false,false,true,true,false,true,false,true,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385877131097)^((385877131097-1)/2) ≠ 1 :=
      @power_ne_one 385877131097 3 ((385877131097-1)/2) [false,false,true,true,false,true,false,true,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (3 : ZMod 385877131097)^((385877131097-1)/107) ≠ 1 :=
      @power_ne_one 385877131097 3 ((385877131097-1)/107) [false,false,false,true,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true,false,true,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h443 : (3 : ZMod 385877131097)^((385877131097-1)/443) ≠ 1 :=
      @power_ne_one 385877131097 3 ((385877131097-1)/443) [false,false,false,true,false,false,false,true,false,false,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h911 : (3 : ZMod 385877131097)^((385877131097-1)/911) ≠ 1 :=
      @power_ne_one 385877131097 3 ((385877131097-1)/911) [false,false,false,true,false,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1117 : (3 : ZMod 385877131097)^((385877131097-1)/1117) ≠ 1 :=
      @power_ne_one 385877131097 3 ((385877131097-1)/1117) [false,false,false,true,true,true,false,false,true,true,true,false,false,false,true,false,true,true,true,false,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime107,h107,prime443,h443,prime911,h911,prime1117,h1117,True.intro⟩

theorem prime385877134081 : Nat.Prime 385877134081 := by
  apply prime_of_checked 385877134081 7 [2,2,2,2,2,2,2,2,3,3,5,503,66593] (by decide +kernel)
  · exact @power_one 385877134081 7 (385877134081-1) [false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 385877134081)^((385877134081-1)/2) ≠ 1 :=
      @power_ne_one 385877134081 7 ((385877134081-1)/2) [false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 385877134081)^((385877134081-1)/3) ≠ 1 :=
      @power_ne_one 385877134081 7 ((385877134081-1)/3) [false,false,false,false,false,false,false,false,true,false,false,true,true,false,false,true,false,false,false,false,true,true,false,true,false,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 385877134081)^((385877134081-1)/5) ≠ 1 :=
      @power_ne_one 385877134081 7 ((385877134081-1)/5) [false,false,false,false,false,false,false,false,true,true,true,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h503 : (7 : ZMod 385877134081)^((385877134081-1)/503) ≠ 1 :=
      @power_ne_one 385877134081 7 ((385877134081-1)/503) [false,false,false,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h66593 : (7 : ZMod 385877134081)^((385877134081-1)/66593) ≠ 1 :=
      @power_ne_one 385877134081 7 ((385877134081-1)/66593) [false,false,false,false,false,false,false,false,true,true,false,true,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime503,h503,prime66593,h66593,True.intro⟩

theorem prime385894603921 : Nat.Prime 385894603921 := by
  apply prime_of_checked 385894603921 13 [2,2,2,2,3,5,7,7,29,1131523] (by decide +kernel)
  · exact @power_one 385894603921 13 (385894603921-1) [false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,false,true,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 385894603921)^((385894603921-1)/2) ≠ 1 :=
      @power_ne_one 385894603921 13 ((385894603921-1)/2) [false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,false,true,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 385894603921)^((385894603921-1)/3) ≠ 1 :=
      @power_ne_one 385894603921 13 ((385894603921-1)/3) [false,false,false,false,true,true,false,false,false,false,true,false,true,true,true,false,true,false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (13 : ZMod 385894603921)^((385894603921-1)/5) ≠ 1 :=
      @power_ne_one 385894603921 13 ((385894603921-1)/5) [false,false,false,false,true,false,true,false,true,true,true,true,true,false,true,true,false,false,false,true,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 385894603921)^((385894603921-1)/7) ≠ 1 :=
      @power_ne_one 385894603921 13 ((385894603921-1)/7) [false,false,false,false,true,true,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (13 : ZMod 385894603921)^((385894603921-1)/29) ≠ 1 :=
      @power_ne_one 385894603921 13 ((385894603921-1)/29) [false,false,false,false,true,false,true,true,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1131523 : (13 : ZMod 385894603921)^((385894603921-1)/1131523) ≠ 1 :=
      @power_ne_one 385894603921 13 ((385894603921-1)/1131523) [false,false,false,false,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime7,h7,prime29,h29,prime1131523,h1131523,True.intro⟩

theorem prime385894614257 : Nat.Prime 385894614257 := by
  apply prime_of_checked 385894614257 3 [2,2,2,2,317,673,113051] (by decide +kernel)
  · exact @power_one 385894614257 3 (385894614257-1) [false,false,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385894614257)^((385894614257-1)/2) ≠ 1 :=
      @power_ne_one 385894614257 3 ((385894614257-1)/2) [false,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h317 : (3 : ZMod 385894614257)^((385894614257-1)/317) ≠ 1 :=
      @power_ne_one 385894614257 3 ((385894614257-1)/317) [false,false,false,false,true,true,false,true,true,true,true,false,false,false,false,false,true,true,true,true,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h673 : (3 : ZMod 385894614257)^((385894614257-1)/673) ≠ 1 :=
      @power_ne_one 385894614257 3 ((385894614257-1)/673) [false,false,false,false,true,true,true,true,false,true,true,true,false,false,true,false,true,false,true,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h113051 : (3 : ZMod 385894614257)^((385894614257-1)/113051) ≠ 1 :=
      @power_ne_one 385894614257 3 ((385894614257-1)/113051) [false,false,false,false,true,false,true,true,true,false,true,false,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime317,h317,prime673,h673,prime113051,h113051,True.intro⟩

theorem prime385894614851 : Nat.Prime 385894614851 := by
  apply prime_of_checked 385894614851 2 [2,5,5,761,1607,6311] (by decide +kernel)
  · exact @power_one 385894614851 2 (385894614851-1) [false,true,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,false,true,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385894614851)^((385894614851-1)/2) ≠ 1 :=
      @power_ne_one 385894614851 2 ((385894614851-1)/2) [true,false,false,false,false,true,false,true,true,true,false,false,false,false,true,false,false,true,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 385894614851)^((385894614851-1)/5) ≠ 1 :=
      @power_ne_one 385894614851 2 ((385894614851-1)/5) [false,true,false,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,false,true,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h761 : (2 : ZMod 385894614851)^((385894614851-1)/761) ≠ 1 :=
      @power_ne_one 385894614851 2 ((385894614851-1)/761) [false,true,false,false,true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1607 : (2 : ZMod 385894614851)^((385894614851-1)/1607) ≠ 1 :=
      @power_ne_one 385894614851 2 ((385894614851-1)/1607) [false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,false,false,false,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6311 : (2 : ZMod 385894614851)^((385894614851-1)/6311) ≠ 1 :=
      @power_ne_one 385894614851 2 ((385894614851-1)/6311) [false,true,true,true,false,true,true,true,false,false,true,false,false,false,false,false,true,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime761,h761,prime1607,h1607,prime6311,h6311,True.intro⟩

theorem prime385894614883 : Nat.Prime 385894614883 := by
  apply prime_of_checked 385894614883 3 [2,3,7,23,29,37,372299] (by decide +kernel)
  · exact @power_one 385894614883 3 (385894614883-1) [false,true,false,false,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385894614883)^((385894614883-1)/2) ≠ 1 :=
      @power_ne_one 385894614883 3 ((385894614883-1)/2) [true,false,false,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 385894614883)^((385894614883-1)/3) ≠ 1 :=
      @power_ne_one 385894614883 3 ((385894614883-1)/3) [false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 385894614883)^((385894614883-1)/7) ≠ 1 :=
      @power_ne_one 385894614883 3 ((385894614883-1)/7) [false,true,true,true,false,false,false,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 385894614883)^((385894614883-1)/23) ≠ 1 :=
      @power_ne_one 385894614883 3 ((385894614883-1)/23) [false,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,false,false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 385894614883)^((385894614883-1)/29) ≠ 1 :=
      @power_ne_one 385894614883 3 ((385894614883-1)/29) [false,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 385894614883)^((385894614883-1)/37) ≠ 1 :=
      @power_ne_one 385894614883 3 ((385894614883-1)/37) [false,true,false,true,true,true,false,false,true,true,false,false,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h372299 : (3 : ZMod 385894614883)^((385894614883-1)/372299) ≠ 1 :=
      @power_ne_one 385894614883 3 ((385894614883-1)/372299) [false,true,true,false,false,true,true,true,false,false,false,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime23,h23,prime29,h29,prime37,h37,prime372299,h372299,True.intro⟩

theorem prime385901271187 : Nat.Prime 385901271187 := by
  apply prime_of_checked 385901271187 2 [2,3,307,209501233] (by decide +kernel)
  · exact @power_one 385901271187 2 (385901271187-1) [false,true,false,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385901271187)^((385901271187-1)/2) ≠ 1 :=
      @power_ne_one 385901271187 2 ((385901271187-1)/2) [true,false,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 385901271187)^((385901271187-1)/3) ≠ 1 :=
      @power_ne_one 385901271187 2 ((385901271187-1)/3) [false,true,true,false,false,false,false,true,true,false,true,true,true,false,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h307 : (2 : ZMod 385901271187)^((385901271187-1)/307) ≠ 1 :=
      @power_ne_one 385901271187 2 ((385901271187-1)/307) [false,true,true,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h209501233 : (2 : ZMod 385901271187)^((385901271187-1)/209501233) ≠ 1 :=
      @power_ne_one 385901271187 2 ((385901271187-1)/209501233) [false,true,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime307,h307,prime209501233,h209501233,True.intro⟩

theorem prime385901291911 : Nat.Prime 385901291911 := by
  apply prime_of_checked 385901291911 11 [2,3,5,107,3547,33893] (by decide +kernel)
  · exact @power_one 385901291911 11 (385901291911-1) [false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 385901291911)^((385901291911-1)/2) ≠ 1 :=
      @power_ne_one 385901291911 11 ((385901291911-1)/2) [true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 385901291911)^((385901291911-1)/3) ≠ 1 :=
      @power_ne_one 385901291911 11 ((385901291911-1)/3) [false,true,false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 385901291911)^((385901291911-1)/5) ≠ 1 :=
      @power_ne_one 385901291911 11 ((385901291911-1)/5) [false,true,true,true,false,false,true,false,false,false,false,true,false,false,true,false,true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h107 : (11 : ZMod 385901291911)^((385901291911-1)/107) ≠ 1 :=
      @power_ne_one 385901291911 11 ((385901291911-1)/107) [false,true,false,false,true,false,false,false,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3547 : (11 : ZMod 385901291911)^((385901291911-1)/3547) ≠ 1 :=
      @power_ne_one 385901291911 11 ((385901291911-1)/3547) [false,true,false,false,true,true,true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h33893 : (11 : ZMod 385901291911)^((385901291911-1)/33893) ≠ 1 :=
      @power_ne_one 385901291911 11 ((385901291911-1)/33893) [false,true,true,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime107,h107,prime3547,h3547,prime33893,h33893,True.intro⟩

theorem prime385922067283 : Nat.Prime 385922067283 := by
  apply prime_of_checked 385922067283 5 [2,3,3,21440114849] (by decide +kernel)
  · exact @power_one 385922067283 5 (385922067283-1) [false,true,false,false,true,false,true,false,true,true,false,true,false,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 385922067283)^((385922067283-1)/2) ≠ 1 :=
      @power_ne_one 385922067283 5 ((385922067283-1)/2) [true,false,false,true,false,true,false,true,true,false,true,false,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 385922067283)^((385922067283-1)/3) ≠ 1 :=
      @power_ne_one 385922067283 5 ((385922067283-1)/3) [false,true,true,false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h21440114849 : (5 : ZMod 385922067283)^((385922067283-1)/21440114849) ≠ 1 :=
      @power_ne_one 385922067283 5 ((385922067283-1)/21440114849) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime21440114849,h21440114849,True.intro⟩

theorem prime385922702929 : Nat.Prime 385922702929 := by
  apply prime_of_checked 385922702929 17 [2,2,2,2,3,7,1148579473] (by decide +kernel)
  · exact @power_one 385922702929 17 (385922702929-1) [false,false,false,false,true,false,true,false,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 385922702929)^((385922702929-1)/2) ≠ 1 :=
      @power_ne_one 385922702929 17 ((385922702929-1)/2) [false,false,false,true,false,true,false,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 385922702929)^((385922702929-1)/3) ≠ 1 :=
      @power_ne_one 385922702929 17 ((385922702929-1)/3) [false,false,false,false,true,true,true,false,true,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 385922702929)^((385922702929-1)/7) ≠ 1 :=
      @power_ne_one 385922702929 17 ((385922702929-1)/7) [false,false,false,false,true,true,false,false,true,true,false,true,true,true,false,true,false,false,true,true,true,false,false,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1148579473 : (17 : ZMod 385922702929)^((385922702929-1)/1148579473) ≠ 1 :=
      @power_ne_one 385922702929 17 ((385922702929-1)/1148579473) [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime1148579473,h1148579473,True.intro⟩

theorem prime385922888401 : Nat.Prime 385922888401 := by
  apply prime_of_checked 385922888401 11 [2,2,2,2,3,5,5,7,113,406577] (by decide +kernel)
  · exact @power_one 385922888401 11 (385922888401-1) [false,false,false,false,true,false,true,true,false,true,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 385922888401)^((385922888401-1)/2) ≠ 1 :=
      @power_ne_one 385922888401 11 ((385922888401-1)/2) [false,false,false,true,false,true,true,false,true,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 385922888401)^((385922888401-1)/3) ≠ 1 :=
      @power_ne_one 385922888401 11 ((385922888401-1)/3) [false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,false,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 385922888401)^((385922888401-1)/5) ≠ 1 :=
      @power_ne_one 385922888401 11 ((385922888401-1)/5) [false,false,false,false,true,false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 385922888401)^((385922888401-1)/7) ≠ 1 :=
      @power_ne_one 385922888401 11 ((385922888401-1)/7) [false,false,false,false,true,true,false,true,false,true,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (11 : ZMod 385922888401)^((385922888401-1)/113) ≠ 1 :=
      @power_ne_one 385922888401 11 ((385922888401-1)/113) [false,false,false,false,true,false,true,true,true,true,true,false,false,false,false,true,false,false,false,false,true,false,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h406577 : (11 : ZMod 385922888401)^((385922888401-1)/406577) ≠ 1 :=
      @power_ne_one 385922888401 11 ((385922888401-1)/406577) [false,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime7,h7,prime113,h113,prime406577,h406577,True.intro⟩

theorem prime385922898721 : Nat.Prime 385922898721 := by
  apply prime_of_checked 385922898721 7 [2,2,2,2,2,3,3,5,59,4542407] (by decide +kernel)
  · exact @power_one 385922898721 7 (385922898721-1) [false,false,false,false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 385922898721)^((385922898721-1)/2) ≠ 1 :=
      @power_ne_one 385922898721 7 ((385922898721-1)/2) [false,false,false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 385922898721)^((385922898721-1)/3) ≠ 1 :=
      @power_ne_one 385922898721 7 ((385922898721-1)/3) [false,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 385922898721)^((385922898721-1)/5) ≠ 1 :=
      @power_ne_one 385922898721 7 ((385922898721-1)/5) [false,false,false,false,false,true,false,true,false,false,false,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (7 : ZMod 385922898721)^((385922898721-1)/59) ≠ 1 :=
      @power_ne_one 385922898721 7 ((385922898721-1)/59) [false,false,false,false,false,true,true,false,true,true,true,true,true,true,false,true,false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4542407 : (7 : ZMod 385922898721)^((385922898721-1)/4542407) ≠ 1 :=
      @power_ne_one 385922898721 7 ((385922898721-1)/4542407) [false,false,false,false,false,true,true,true,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime59,h59,prime4542407,h4542407,True.intro⟩

theorem prime385922899331 : Nat.Prime 385922899331 := by
  apply prime_of_checked 385922899331 2 [2,5,38592289933] (by decide +kernel)
  · exact @power_one 385922899331 2 (385922899331-1) [false,true,false,false,false,false,false,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385922899331)^((385922899331-1)/2) ≠ 1 :=
      @power_ne_one 385922899331 2 ((385922899331-1)/2) [true,false,false,false,false,false,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 385922899331)^((385922899331-1)/5) ≠ 1 :=
      @power_ne_one 385922899331 2 ((385922899331-1)/5) [false,true,false,true,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h38592289933 : (2 : ZMod 385922899331)^((385922899331-1)/38592289933) ≠ 1 :=
      @power_ne_one 385922899331 2 ((385922899331-1)/38592289933) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime38592289933,h38592289933,True.intro⟩

theorem prime385925395451 : Nat.Prime 385925395451 := by
  apply prime_of_checked 385925395451 2 [2,5,5,7,17,71,271,3371] (by decide +kernel)
  · exact @power_one 385925395451 2 (385925395451-1) [false,true,false,true,true,true,true,true,true,true,false,false,true,true,false,false,false,true,false,false,true,true,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385925395451)^((385925395451-1)/2) ≠ 1 :=
      @power_ne_one 385925395451 2 ((385925395451-1)/2) [true,false,true,true,true,true,true,true,true,false,false,true,true,false,false,false,true,false,false,true,true,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 385925395451)^((385925395451-1)/5) ≠ 1 :=
      @power_ne_one 385925395451 2 ((385925395451-1)/5) [false,true,false,false,true,true,false,false,true,true,true,false,true,false,true,true,false,true,true,false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 385925395451)^((385925395451-1)/7) ≠ 1 :=
      @power_ne_one 385925395451 2 ((385925395451-1)/7) [false,true,true,false,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,false,false,true,false,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 385925395451)^((385925395451-1)/17) ≠ 1 :=
      @power_ne_one 385925395451 2 ((385925395451-1)/17) [false,true,false,true,true,false,true,false,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 385925395451)^((385925395451-1)/71) ≠ 1 :=
      @power_ne_one 385925395451 2 ((385925395451-1)/71) [false,true,true,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h271 : (2 : ZMod 385925395451)^((385925395451-1)/271) ≠ 1 :=
      @power_ne_one 385925395451 2 ((385925395451-1)/271) [false,true,true,false,false,true,true,false,false,false,false,true,true,true,false,true,true,false,false,false,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3371 : (2 : ZMod 385925395451)^((385925395451-1)/3371) ≠ 1 :=
      @power_ne_one 385925395451 2 ((385925395451-1)/3371) [false,true,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime7,h7,prime17,h17,prime71,h71,prime271,h271,prime3371,h3371,True.intro⟩

theorem prime385925441819 : Nat.Prime 385925441819 := by
  apply prime_of_checked 385925441819 2 [2,7,27566102987] (by decide +kernel)
  · exact @power_one 385925441819 2 (385925441819-1) [false,true,false,true,true,false,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,true,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385925441819)^((385925441819-1)/2) ≠ 1 :=
      @power_ne_one 385925441819 2 ((385925441819-1)/2) [true,false,true,true,false,false,false,true,false,false,true,false,true,true,true,false,true,false,false,true,true,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 385925441819)^((385925441819-1)/7) ≠ 1 :=
      @power_ne_one 385925441819 2 ((385925441819-1)/7) [false,true,true,false,true,false,false,true,true,true,false,false,true,true,false,true,false,true,false,false,false,true,false,false,false,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h27566102987 : (2 : ZMod 385925441819)^((385925441819-1)/27566102987) ≠ 1 :=
      @power_ne_one 385925441819 2 ((385925441819-1)/27566102987) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime27566102987,h27566102987,True.intro⟩

theorem prime385925449739 : Nat.Prime 385925449739 := by
  apply prime_of_checked 385925449739 2 [2,189391,1018859] (by decide +kernel)
  · exact @power_one 385925449739 2 (385925449739-1) [false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385925449739)^((385925449739-1)/2) ≠ 1 :=
      @power_ne_one 385925449739 2 ((385925449739-1)/2) [true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h189391 : (2 : ZMod 385925449739)^((385925449739-1)/189391) ≠ 1 :=
      @power_ne_one 385925449739 2 ((385925449739-1)/189391) [false,true,true,false,true,false,true,true,true,true,true,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1018859 : (2 : ZMod 385925449739)^((385925449739-1)/1018859) ≠ 1 :=
      @power_ne_one 385925449739 2 ((385925449739-1)/1018859) [false,true,true,true,true,false,false,true,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime189391,h189391,prime1018859,h1018859,True.intro⟩

theorem prime385925449747 : Nat.Prime 385925449747 := by
  apply prime_of_checked 385925449747 3 [2,3,2953,21781547] (by decide +kernel)
  · exact @power_one 385925449747 3 (385925449747-1) [false,true,false,false,true,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385925449747)^((385925449747-1)/2) ≠ 1 :=
      @power_ne_one 385925449747 3 ((385925449747-1)/2) [true,false,false,true,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 385925449747)^((385925449747-1)/3) ≠ 1 :=
      @power_ne_one 385925449747 3 ((385925449747-1)/3) [false,true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2953 : (3 : ZMod 385925449747)^((385925449747-1)/2953) ≠ 1 :=
      @power_ne_one 385925449747 3 ((385925449747-1)/2953) [false,true,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h21781547 : (3 : ZMod 385925449747)^((385925449747-1)/21781547) ≠ 1 :=
      @power_ne_one 385925449747 3 ((385925449747-1)/21781547) [false,true,true,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime2953,h2953,prime21781547,h21781547,True.intro⟩

theorem prime385933188799 : Nat.Prime 385933188799 := by
  apply prime_of_checked 385933188799 3 [2,3,3,21440732711] (by decide +kernel)
  · exact @power_one 385933188799 3 (385933188799-1) [false,true,true,true,true,true,false,true,false,true,true,true,true,false,false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 385933188799)^((385933188799-1)/2) ≠ 1 :=
      @power_ne_one 385933188799 3 ((385933188799-1)/2) [true,true,true,true,true,false,true,false,true,true,true,true,false,false,false,true,false,false,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 385933188799)^((385933188799-1)/3) ≠ 1 :=
      @power_ne_one 385933188799 3 ((385933188799-1)/3) [false,true,false,true,false,true,true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h21440732711 : (3 : ZMod 385933188799)^((385933188799-1)/21440732711) ≠ 1 :=
      @power_ne_one 385933188799 3 ((385933188799-1)/21440732711) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime21440732711,h21440732711,True.intro⟩

theorem prime385933628027 : Nat.Prime 385933628027 := by
  apply prime_of_checked 385933628027 2 [2,192966814013] (by decide +kernel)
  · exact @power_one 385933628027 2 (385933628027-1) [false,true,false,true,true,true,true,false,false,true,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 385933628027)^((385933628027-1)/2) ≠ 1 :=
      @power_ne_one 385933628027 2 ((385933628027-1)/2) [true,false,true,true,true,true,false,false,true,false,false,true,false,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h192966814013 : (2 : ZMod 385933628027)^((385933628027-1)/192966814013) ≠ 1 :=
      @power_ne_one 385933628027 2 ((385933628027-1)/192966814013) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime192966814013,h192966814013,True.intro⟩

end A154258.ThreePrime621241
