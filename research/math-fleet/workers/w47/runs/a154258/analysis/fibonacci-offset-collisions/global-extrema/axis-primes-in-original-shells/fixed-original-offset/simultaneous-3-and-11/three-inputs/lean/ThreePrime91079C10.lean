import Mathlib
import ThreePrime91079C9
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime91079
open A154258.KernelPratt

theorem prime8295372881 : Nat.Prime 8295372881 := by
  apply prime_of_checked 8295372881 3 [2,2,2,2,5,79,1312559] (by decide +kernel)
  · exact @power_one 8295372881 3 (8295372881-1) [false,false,false,false,true,false,true,false,false,false,false,true,true,false,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8295372881)^((8295372881-1)/2) ≠ 1 :=
      @power_ne_one 8295372881 3 ((8295372881-1)/2) [false,false,false,true,false,true,false,false,false,false,true,true,false,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 8295372881)^((8295372881-1)/5) ≠ 1 :=
      @power_ne_one 8295372881 3 ((8295372881-1)/5) [false,false,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 8295372881)^((8295372881-1)/79) ≠ 1 :=
      @power_ne_one 8295372881 3 ((8295372881-1)/79) [false,false,false,false,true,true,false,true,false,true,true,true,true,true,false,false,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1312559 : (3 : ZMod 8295372881)^((8295372881-1)/1312559) ≠ 1 :=
      @power_ne_one 8295372881 3 ((8295372881-1)/1312559) [false,false,false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime79,h79,prime1312559,h1312559,True.intro⟩

theorem prime8295373747 : Nat.Prime 8295373747 := by
  apply prime_of_checked 8295373747 2 [2,3,3,11,83,653,773] (by decide +kernel)
  · exact @power_one 8295373747 2 (8295373747-1) [false,true,false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295373747)^((8295373747-1)/2) ≠ 1 :=
      @power_ne_one 8295373747 2 ((8295373747-1)/2) [true,false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8295373747)^((8295373747-1)/3) ≠ 1 :=
      @power_ne_one 8295373747 2 ((8295373747-1)/3) [false,true,true,false,false,true,true,true,true,true,false,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 8295373747)^((8295373747-1)/11) ≠ 1 :=
      @power_ne_one 8295373747 2 ((8295373747-1)/11) [false,true,true,false,true,false,true,false,false,false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 8295373747)^((8295373747-1)/83) ≠ 1 :=
      @power_ne_one 8295373747 2 ((8295373747-1)/83) [false,true,true,false,false,false,true,false,true,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h653 : (2 : ZMod 8295373747)^((8295373747-1)/653) ≠ 1 :=
      @power_ne_one 8295373747 2 ((8295373747-1)/653) [false,true,false,true,true,true,true,true,false,true,true,false,true,false,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h773 : (2 : ZMod 8295373747)^((8295373747-1)/773) ≠ 1 :=
      @power_ne_one 8295373747 2 ((8295373747-1)/773) [false,true,false,true,false,false,false,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime83,h83,prime653,h653,prime773,h773,True.intro⟩

theorem prime8295373763 : Nat.Prime 8295373763 := by
  apply prime_of_checked 8295373763 2 [2,13,31,463,22229] (by decide +kernel)
  · exact @power_one 8295373763 2 (8295373763-1) [false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295373763)^((8295373763-1)/2) ≠ 1 :=
      @power_ne_one 8295373763 2 ((8295373763-1)/2) [true,false,false,false,false,true,true,true,true,false,true,true,false,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 8295373763)^((8295373763-1)/13) ≠ 1 :=
      @power_ne_one 8295373763 2 ((8295373763-1)/13) [false,true,false,true,false,false,true,false,false,false,false,true,true,true,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 8295373763)^((8295373763-1)/31) ≠ 1 :=
      @power_ne_one 8295373763 2 ((8295373763-1)/31) [false,true,true,true,true,true,true,true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h463 : (2 : ZMod 8295373763)^((8295373763-1)/463) ≠ 1 :=
      @power_ne_one 8295373763 2 ((8295373763-1)/463) [false,true,true,true,true,false,false,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h22229 : (2 : ZMod 8295373763)^((8295373763-1)/22229) ≠ 1 :=
      @power_ne_one 8295373763 2 ((8295373763-1)/22229) [false,true,false,true,true,true,false,true,true,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime31,h31,prime463,h463,prime22229,h22229,True.intro⟩

theorem prime8295375721 : Nat.Prime 8295375721 := by
  apply prime_of_checked 8295375721 17 [2,2,2,3,5,69128131] (by decide +kernel)
  · exact @power_one 8295375721 17 (8295375721-1) [false,false,false,true,false,true,true,false,true,true,false,false,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 8295375721)^((8295375721-1)/2) ≠ 1 :=
      @power_ne_one 8295375721 17 ((8295375721-1)/2) [false,false,true,false,true,true,false,true,true,false,false,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 8295375721)^((8295375721-1)/3) ≠ 1 :=
      @power_ne_one 8295375721 17 ((8295375721-1)/3) [false,false,false,true,true,true,true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 8295375721)^((8295375721-1)/5) ≠ 1 :=
      @power_ne_one 8295375721 17 ((8295375721-1)/5) [false,false,false,true,false,false,true,false,false,true,false,true,true,true,true,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h69128131 : (17 : ZMod 8295375721)^((8295375721-1)/69128131) ≠ 1 :=
      @power_ne_one 8295375721 17 ((8295375721-1)/69128131) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime69128131,h69128131,True.intro⟩

theorem prime8295376289 : Nat.Prime 8295376289 := by
  apply prime_of_checked 8295376289 6 [2,2,2,2,2,19,13643711] (by decide +kernel)
  · exact @power_one 8295376289 6 (8295376289-1) [false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 8295376289)^((8295376289-1)/2) ≠ 1 :=
      @power_ne_one 8295376289 6 ((8295376289-1)/2) [false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 8295376289)^((8295376289-1)/19) ≠ 1 :=
      @power_ne_one 8295376289 6 ((8295376289-1)/19) [false,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13643711 : (6 : ZMod 8295376289)^((8295376289-1)/13643711) ≠ 1 :=
      @power_ne_one 8295376289 6 ((8295376289-1)/13643711) [false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime19,h19,prime13643711,h13643711,True.intro⟩

theorem prime8295377483 : Nat.Prime 8295377483 := by
  apply prime_of_checked 8295377483 2 [2,7,7,7,31,390077] (by decide +kernel)
  · exact @power_one 8295377483 2 (8295377483-1) [false,true,false,true,false,false,true,false,false,true,false,true,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295377483)^((8295377483-1)/2) ≠ 1 :=
      @power_ne_one 8295377483 2 ((8295377483-1)/2) [true,false,true,false,false,true,false,false,true,false,true,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 8295377483)^((8295377483-1)/7) ≠ 1 :=
      @power_ne_one 8295377483 2 ((8295377483-1)/7) [false,true,true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 8295377483)^((8295377483-1)/31) ≠ 1 :=
      @power_ne_one 8295377483 2 ((8295377483-1)/31) [false,true,true,false,true,true,true,false,false,false,true,false,false,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h390077 : (2 : ZMod 8295377483)^((8295377483-1)/390077) ≠ 1 :=
      @power_ne_one 8295377483 2 ((8295377483-1)/390077) [false,true,false,false,true,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime7,h7,prime7,h7,prime31,h31,prime390077,h390077,True.intro⟩

theorem prime8295378659 : Nat.Prime 8295378659 := by
  apply prime_of_checked 8295378659 6 [2,7,7,84646721] (by decide +kernel)
  · exact @power_one 8295378659 6 (8295378659-1) [false,true,false,false,false,true,true,true,false,true,true,true,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 8295378659)^((8295378659-1)/2) ≠ 1 :=
      @power_ne_one 8295378659 6 ((8295378659-1)/2) [true,false,false,false,true,true,true,false,true,true,true,false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 8295378659)^((8295378659-1)/7) ≠ 1 :=
      @power_ne_one 8295378659 6 ((8295378659-1)/7) [false,true,true,true,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h84646721 : (6 : ZMod 8295378659)^((8295378659-1)/84646721) ≠ 1 :=
      @power_ne_one 8295378659 6 ((8295378659-1)/84646721) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime7,h7,prime84646721,h84646721,True.intro⟩

theorem prime8295380083 : Nat.Prime 8295380083 := by
  apply prime_of_checked 8295380083 2 [2,3,3,11,41895859] (by decide +kernel)
  · exact @power_one 8295380083 2 (8295380083-1) [false,true,false,false,true,true,true,false,false,false,true,false,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295380083)^((8295380083-1)/2) ≠ 1 :=
      @power_ne_one 8295380083 2 ((8295380083-1)/2) [true,false,false,true,true,true,false,false,false,true,false,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8295380083)^((8295380083-1)/3) ≠ 1 :=
      @power_ne_one 8295380083 2 ((8295380083-1)/3) [false,true,true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 8295380083)^((8295380083-1)/11) ≠ 1 :=
      @power_ne_one 8295380083 2 ((8295380083-1)/11) [false,true,true,false,true,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41895859 : (2 : ZMod 8295380083)^((8295380083-1)/41895859) ≠ 1 :=
      @power_ne_one 8295380083 2 ((8295380083-1)/41895859) [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime41895859,h41895859,True.intro⟩

theorem prime8295380609 : Nat.Prime 8295380609 := by
  apply prime_of_checked 8295380609 3 [2,2,2,2,2,2,2,64807661] (by decide +kernel)
  · exact @power_one 8295380609 3 (8295380609-1) [false,false,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8295380609)^((8295380609-1)/2) ≠ 1 :=
      @power_ne_one 8295380609 3 ((8295380609-1)/2) [false,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h64807661 : (3 : ZMod 8295380609)^((8295380609-1)/64807661) ≠ 1 :=
      @power_ne_one 8295380609 3 ((8295380609-1)/64807661) [false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime64807661,h64807661,True.intro⟩

theorem prime8295380633 : Nat.Prime 8295380633 := by
  apply prime_of_checked 8295380633 3 [2,2,2,7,11,29,421,1103] (by decide +kernel)
  · exact @power_one 8295380633 3 (8295380633-1) [false,false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 8295380633)^((8295380633-1)/2) ≠ 1 :=
      @power_ne_one 8295380633 3 ((8295380633-1)/2) [false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 8295380633)^((8295380633-1)/7) ≠ 1 :=
      @power_ne_one 8295380633 3 ((8295380633-1)/7) [false,false,false,true,false,true,false,true,false,true,true,true,true,true,true,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 8295380633)^((8295380633-1)/11) ≠ 1 :=
      @power_ne_one 8295380633 3 ((8295380633-1)/11) [false,false,false,true,false,false,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 8295380633)^((8295380633-1)/29) ≠ 1 :=
      @power_ne_one 8295380633 3 ((8295380633-1)/29) [false,false,false,true,true,true,true,false,true,false,true,true,true,true,false,true,false,false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h421 : (3 : ZMod 8295380633)^((8295380633-1)/421) ≠ 1 :=
      @power_ne_one 8295380633 3 ((8295380633-1)/421) [false,false,false,true,true,true,false,true,false,false,false,true,false,true,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1103 : (3 : ZMod 8295380633)^((8295380633-1)/1103) ≠ 1 :=
      @power_ne_one 8295380633 3 ((8295380633-1)/1103) [false,false,false,true,false,true,true,true,true,false,false,false,false,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime11,h11,prime29,h29,prime421,h421,prime1103,h1103,True.intro⟩

theorem prime8295382591 : Nat.Prime 8295382591 := by
  apply prime_of_checked 8295382591 11 [2,3,5,11,25137523] (by decide +kernel)
  · exact @power_one 8295382591 11 (8295382591-1) [false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 8295382591)^((8295382591-1)/2) ≠ 1 :=
      @power_ne_one 8295382591 11 ((8295382591-1)/2) [true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 8295382591)^((8295382591-1)/3) ≠ 1 :=
      @power_ne_one 8295382591 11 ((8295382591-1)/3) [false,true,false,true,false,true,true,false,true,true,true,true,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 8295382591)^((8295382591-1)/5) ≠ 1 :=
      @power_ne_one 8295382591 11 ((8295382591-1)/5) [false,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 8295382591)^((8295382591-1)/11) ≠ 1 :=
      @power_ne_one 8295382591 11 ((8295382591-1)/11) [false,true,false,true,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h25137523 : (11 : ZMod 8295382591)^((8295382591-1)/25137523) ≠ 1 :=
      @power_ne_one 8295382591 11 ((8295382591-1)/25137523) [false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime25137523,h25137523,True.intro⟩

theorem prime8295382651 : Nat.Prime 8295382651 := by
  apply prime_of_checked 8295382651 2 [2,3,5,5,167,331153] (by decide +kernel)
  · exact @power_one 8295382651 2 (8295382651-1) [false,true,false,true,true,true,true,false,false,true,true,true,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295382651)^((8295382651-1)/2) ≠ 1 :=
      @power_ne_one 8295382651 2 ((8295382651-1)/2) [true,false,true,true,true,true,false,false,true,true,true,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8295382651)^((8295382651-1)/3) ≠ 1 :=
      @power_ne_one 8295382651 2 ((8295382651-1)/3) [false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 8295382651)^((8295382651-1)/5) ≠ 1 :=
      @power_ne_one 8295382651 2 ((8295382651-1)/5) [false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h167 : (2 : ZMod 8295382651)^((8295382651-1)/167) ≠ 1 :=
      @power_ne_one 8295382651 2 ((8295382651-1)/167) [false,true,true,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h331153 : (2 : ZMod 8295382651)^((8295382651-1)/331153) ≠ 1 :=
      @power_ne_one 8295382651 2 ((8295382651-1)/331153) [false,true,false,true,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime167,h167,prime331153,h331153,True.intro⟩

theorem prime8295383099 : Nat.Prime 8295383099 := by
  apply prime_of_checked 8295383099 2 [2,43,3583,26921] (by decide +kernel)
  · exact @power_one 8295383099 2 (8295383099-1) [false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295383099)^((8295383099-1)/2) ≠ 1 :=
      @power_ne_one 8295383099 2 ((8295383099-1)/2) [true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 8295383099)^((8295383099-1)/43) ≠ 1 :=
      @power_ne_one 8295383099 2 ((8295383099-1)/43) [false,true,true,true,false,true,false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3583 : (2 : ZMod 8295383099)^((8295383099-1)/3583) ≠ 1 :=
      @power_ne_one 8295383099 2 ((8295383099-1)/3583) [false,true,true,false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h26921 : (2 : ZMod 8295383099)^((8295383099-1)/26921) ≠ 1 :=
      @power_ne_one 8295383099 2 ((8295383099-1)/26921) [false,true,false,true,false,true,false,true,true,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime43,h43,prime3583,h3583,prime26921,h26921,True.intro⟩

theorem prime8295383617 : Nat.Prime 8295383617 := by
  apply prime_of_checked 8295383617 10 [2,2,2,2,2,2,3,13,53,73,859] (by decide +kernel)
  · exact @power_one 8295383617 10 (8295383617-1) [false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 8295383617)^((8295383617-1)/2) ≠ 1 :=
      @power_ne_one 8295383617 10 ((8295383617-1)/2) [false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 8295383617)^((8295383617-1)/3) ≠ 1 :=
      @power_ne_one 8295383617 10 ((8295383617-1)/3) [false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (10 : ZMod 8295383617)^((8295383617-1)/13) ≠ 1 :=
      @power_ne_one 8295383617 10 ((8295383617-1)/13) [false,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (10 : ZMod 8295383617)^((8295383617-1)/53) ≠ 1 :=
      @power_ne_one 8295383617 10 ((8295383617-1)/53) [false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (10 : ZMod 8295383617)^((8295383617-1)/73) ≠ 1 :=
      @power_ne_one 8295383617 10 ((8295383617-1)/73) [false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,true,true,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h859 : (10 : ZMod 8295383617)^((8295383617-1)/859) ≠ 1 :=
      @power_ne_one 8295383617 10 ((8295383617-1)/859) [false,false,false,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime53,h53,prime73,h73,prime859,h859,True.intro⟩

theorem prime8295383659 : Nat.Prime 8295383659 := by
  apply prime_of_checked 8295383659 2 [2,3,449,3079207] (by decide +kernel)
  · exact @power_one 8295383659 2 (8295383659-1) [false,true,false,true,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295383659)^((8295383659-1)/2) ≠ 1 :=
      @power_ne_one 8295383659 2 ((8295383659-1)/2) [true,false,true,false,true,true,false,false,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8295383659)^((8295383659-1)/3) ≠ 1 :=
      @power_ne_one 8295383659 2 ((8295383659-1)/3) [false,true,true,true,false,false,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h449 : (2 : ZMod 8295383659)^((8295383659-1)/449) ≠ 1 :=
      @power_ne_one 8295383659 2 ((8295383659-1)/449) [false,true,false,true,false,true,true,true,false,false,false,true,false,true,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3079207 : (2 : ZMod 8295383659)^((8295383659-1)/3079207) ≠ 1 :=
      @power_ne_one 8295383659 2 ((8295383659-1)/3079207) [false,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime449,h449,prime3079207,h3079207,True.intro⟩

theorem prime8295383939 : Nat.Prime 8295383939 := by
  apply prime_of_checked 8295383939 2 [2,29,163,827,1061] (by decide +kernel)
  · exact @power_one 8295383939 2 (8295383939-1) [false,true,false,false,false,false,false,true,true,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295383939)^((8295383939-1)/2) ≠ 1 :=
      @power_ne_one 8295383939 2 ((8295383939-1)/2) [true,false,false,false,false,false,true,true,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 8295383939)^((8295383939-1)/29) ≠ 1 :=
      @power_ne_one 8295383939 2 ((8295383939-1)/29) [false,true,false,true,false,true,true,true,true,false,true,true,true,true,false,true,false,false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 8295383939)^((8295383939-1)/163) ≠ 1 :=
      @power_ne_one 8295383939 2 ((8295383939-1)/163) [false,true,true,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h827 : (2 : ZMod 8295383939)^((8295383939-1)/827) ≠ 1 :=
      @power_ne_one 8295383939 2 ((8295383939-1)/827) [false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1061 : (2 : ZMod 8295383939)^((8295383939-1)/1061) ≠ 1 :=
      @power_ne_one 8295383939 2 ((8295383939-1)/1061) [false,true,false,true,true,false,true,true,false,false,true,true,false,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime29,h29,prime163,h163,prime827,h827,prime1061,h1061,True.intro⟩

theorem prime8295383947 : Nat.Prime 8295383947 := by
  apply prime_of_checked 8295383947 2 [2,3,1382563991] (by decide +kernel)
  · exact @power_one 8295383947 2 (8295383947-1) [false,true,false,true,false,false,false,true,true,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295383947)^((8295383947-1)/2) ≠ 1 :=
      @power_ne_one 8295383947 2 ((8295383947-1)/2) [true,false,true,false,false,false,true,true,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8295383947)^((8295383947-1)/3) ≠ 1 :=
      @power_ne_one 8295383947 2 ((8295383947-1)/3) [false,true,true,true,false,true,false,false,true,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1382563991 : (2 : ZMod 8295383947)^((8295383947-1)/1382563991) ≠ 1 :=
      @power_ne_one 8295383947 2 ((8295383947-1)/1382563991) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1382563991,h1382563991,True.intro⟩

theorem prime8295384049 : Nat.Prime 8295384049 := by
  apply prime_of_checked 8295384049 11 [2,2,2,2,3,7,7,3526949] (by decide +kernel)
  · exact @power_one 8295384049 11 (8295384049-1) [false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 8295384049)^((8295384049-1)/2) ≠ 1 :=
      @power_ne_one 8295384049 11 ((8295384049-1)/2) [false,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 8295384049)^((8295384049-1)/3) ≠ 1 :=
      @power_ne_one 8295384049 11 ((8295384049-1)/3) [false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 8295384049)^((8295384049-1)/7) ≠ 1 :=
      @power_ne_one 8295384049 11 ((8295384049-1)/7) [false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3526949 : (11 : ZMod 8295384049)^((8295384049-1)/3526949) ≠ 1 :=
      @power_ne_one 8295384049 11 ((8295384049-1)/3526949) [false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime3526949,h3526949,True.intro⟩

theorem prime8295384067 : Nat.Prime 8295384067 := by
  apply prime_of_checked 8295384067 2 [2,3,809,1708979] (by decide +kernel)
  · exact @power_one 8295384067 2 (8295384067-1) [false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295384067)^((8295384067-1)/2) ≠ 1 :=
      @power_ne_one 8295384067 2 ((8295384067-1)/2) [true,false,false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8295384067)^((8295384067-1)/3) ≠ 1 :=
      @power_ne_one 8295384067 2 ((8295384067-1)/3) [false,true,true,false,true,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h809 : (2 : ZMod 8295384067)^((8295384067-1)/809) ≠ 1 :=
      @power_ne_one 8295384067 2 ((8295384067-1)/809) [false,true,false,false,true,true,false,false,false,true,true,false,true,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1708979 : (2 : ZMod 8295384067)^((8295384067-1)/1708979) ≠ 1 :=
      @power_ne_one 8295384067 2 ((8295384067-1)/1708979) [false,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime809,h809,prime1708979,h1708979,True.intro⟩

theorem prime8295384179 : Nat.Prime 8295384179 := by
  apply prime_of_checked 8295384179 2 [2,31,109,1227491] (by decide +kernel)
  · exact @power_one 8295384179 2 (8295384179-1) [false,true,false,false,true,true,true,false,false,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8295384179)^((8295384179-1)/2) ≠ 1 :=
      @power_ne_one 8295384179 2 ((8295384179-1)/2) [true,false,false,true,true,true,false,false,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 8295384179)^((8295384179-1)/31) ≠ 1 :=
      @power_ne_one 8295384179 2 ((8295384179-1)/31) [false,true,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 8295384179)^((8295384179-1)/109) ≠ 1 :=
      @power_ne_one 8295384179 2 ((8295384179-1)/109) [false,true,false,true,true,true,true,true,false,true,false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1227491 : (2 : ZMod 8295384179)^((8295384179-1)/1227491) ≠ 1 :=
      @power_ne_one 8295384179 2 ((8295384179-1)/1227491) [false,true,true,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime31,h31,prime109,h109,prime1227491,h1227491,True.intro⟩

theorem prime8295384193 : Nat.Prime 8295384193 := by
  apply prime_of_checked 8295384193 5 [2,2,2,2,2,2,2,3,17,19,47,1423] (by decide +kernel)
  · exact @power_one 8295384193 5 (8295384193-1) [false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 8295384193)^((8295384193-1)/2) ≠ 1 :=
      @power_ne_one 8295384193 5 ((8295384193-1)/2) [false,false,false,false,false,false,true,false,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 8295384193)^((8295384193-1)/3) ≠ 1 :=
      @power_ne_one 8295384193 5 ((8295384193-1)/3) [false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 8295384193)^((8295384193-1)/17) ≠ 1 :=
      @power_ne_one 8295384193 5 ((8295384193-1)/17) [false,false,false,false,false,false,false,true,false,false,true,true,true,true,false,true,true,false,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 8295384193)^((8295384193-1)/19) ≠ 1 :=
      @power_ne_one 8295384193 5 ((8295384193-1)/19) [false,false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 8295384193)^((8295384193-1)/47) ≠ 1 :=
      @power_ne_one 8295384193 5 ((8295384193-1)/47) [false,false,false,false,false,false,false,true,true,true,false,false,false,true,false,false,true,false,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1423 : (5 : ZMod 8295384193)^((8295384193-1)/1423) ≠ 1 :=
      @power_ne_one 8295384193 5 ((8295384193-1)/1423) [false,false,false,false,false,false,false,true,true,true,false,false,true,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime17,h17,prime19,h19,prime47,h47,prime1423,h1423,True.intro⟩

end A154258.ThreePrime91079
