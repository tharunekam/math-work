import Mathlib
import ThreePrime316853C11
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime316853
open A154258.KernelPratt

theorem prime100395802643 : Nat.Prime 100395802643 := by
  apply prime_of_checked 100395802643 2 [2,331,443,342337] (by decide +kernel)
  · exact @power_one 100395802643 2 (100395802643-1) [false,true,false,false,true,false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100395802643)^((100395802643-1)/2) ≠ 1 :=
      @power_ne_one 100395802643 2 ((100395802643-1)/2) [true,false,false,true,false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h331 : (2 : ZMod 100395802643)^((100395802643-1)/331) ≠ 1 :=
      @power_ne_one 100395802643 2 ((100395802643-1)/331) [false,true,true,false,true,true,true,true,false,true,true,false,false,true,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h443 : (2 : ZMod 100395802643)^((100395802643-1)/443) ≠ 1 :=
      @power_ne_one 100395802643 2 ((100395802643-1)/443) [false,true,true,false,true,false,false,false,false,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h342337 : (2 : ZMod 100395802643)^((100395802643-1)/342337) ≠ 1 :=
      @power_ne_one 100395802643 2 ((100395802643-1)/342337) [false,true,false,false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime331,h331,prime443,h443,prime342337,h342337,True.intro⟩

theorem prime100395802651 : Nat.Prime 100395802651 := by
  apply prime_of_checked 100395802651 3 [2,3,5,5,11,13,17,275321] (by decide +kernel)
  · exact @power_one 100395802651 3 (100395802651-1) [false,true,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100395802651)^((100395802651-1)/2) ≠ 1 :=
      @power_ne_one 100395802651 3 ((100395802651-1)/2) [true,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 100395802651)^((100395802651-1)/3) ≠ 1 :=
      @power_ne_one 100395802651 3 ((100395802651-1)/3) [false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 100395802651)^((100395802651-1)/5) ≠ 1 :=
      @power_ne_one 100395802651 3 ((100395802651-1)/5) [false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 100395802651)^((100395802651-1)/11) ≠ 1 :=
      @power_ne_one 100395802651 3 ((100395802651-1)/11) [false,true,true,true,false,false,false,true,false,true,true,true,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 100395802651)^((100395802651-1)/13) ≠ 1 :=
      @power_ne_one 100395802651 3 ((100395802651-1)/13) [false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 100395802651)^((100395802651-1)/17) ≠ 1 :=
      @power_ne_one 100395802651 3 ((100395802651-1)/17) [false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h275321 : (3 : ZMod 100395802651)^((100395802651-1)/275321) ≠ 1 :=
      @power_ne_one 100395802651 3 ((100395802651-1)/275321) [false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime11,h11,prime13,h13,prime17,h17,prime275321,h275321,True.intro⟩

theorem prime100395812249 : Nat.Prime 100395812249 := by
  apply prime_of_checked 100395812249 3 [2,2,2,12549476531] (by decide +kernel)
  · exact @power_one 100395812249 3 (100395812249-1) [false,false,false,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100395812249)^((100395812249-1)/2) ≠ 1 :=
      @power_ne_one 100395812249 3 ((100395812249-1)/2) [false,false,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12549476531 : (3 : ZMod 100395812249)^((100395812249-1)/12549476531) ≠ 1 :=
      @power_ne_one 100395812249 3 ((100395812249-1)/12549476531) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime12549476531,h12549476531,True.intro⟩

theorem prime100395812681 : Nat.Prime 100395812681 := by
  apply prime_of_checked 100395812681 3 [2,2,2,5,17,4001,36901] (by decide +kernel)
  · exact @power_one 100395812681 3 (100395812681-1) [false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100395812681)^((100395812681-1)/2) ≠ 1 :=
      @power_ne_one 100395812681 3 ((100395812681-1)/2) [false,false,true,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 100395812681)^((100395812681-1)/5) ≠ 1 :=
      @power_ne_one 100395812681 3 ((100395812681-1)/5) [false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 100395812681)^((100395812681-1)/17) ≠ 1 :=
      @power_ne_one 100395812681 3 ((100395812681-1)/17) [false,false,false,true,false,false,true,true,false,true,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4001 : (3 : ZMod 100395812681)^((100395812681-1)/4001) ≠ 1 :=
      @power_ne_one 100395812681 3 ((100395812681-1)/4001) [false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h36901 : (3 : ZMod 100395812681)^((100395812681-1)/36901) ≠ 1 :=
      @power_ne_one 100395812681 3 ((100395812681-1)/36901) [false,false,false,true,false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime17,h17,prime4001,h4001,prime36901,h36901,True.intro⟩

theorem prime100395815081 : Nat.Prime 100395815081 := by
  apply prime_of_checked 100395815081 3 [2,2,2,5,11,11,31,669127] (by decide +kernel)
  · exact @power_one 100395815081 3 (100395815081-1) [false,false,false,true,false,true,false,true,false,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100395815081)^((100395815081-1)/2) ≠ 1 :=
      @power_ne_one 100395815081 3 ((100395815081-1)/2) [false,false,true,false,true,false,true,false,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 100395815081)^((100395815081-1)/5) ≠ 1 :=
      @power_ne_one 100395815081 3 ((100395815081-1)/5) [false,false,false,true,false,false,false,true,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 100395815081)^((100395815081-1)/11) ≠ 1 :=
      @power_ne_one 100395815081 3 ((100395815081-1)/11) [false,false,false,true,true,true,true,true,false,true,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 100395815081)^((100395815081-1)/31) ≠ 1 :=
      @power_ne_one 100395815081 3 ((100395815081-1)/31) [false,false,false,true,true,false,true,false,false,true,false,true,true,true,false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h669127 : (3 : ZMod 100395815081)^((100395815081-1)/669127) ≠ 1 :=
      @power_ne_one 100395815081 3 ((100395815081-1)/669127) [false,false,false,true,true,false,false,false,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime11,h11,prime31,h31,prime669127,h669127,True.intro⟩

theorem prime100395815699 : Nat.Prime 100395815699 := by
  apply prime_of_checked 100395815699 2 [2,113,587,859,881] (by decide +kernel)
  · exact @power_one 100395815699 2 (100395815699-1) [false,true,false,false,true,false,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100395815699)^((100395815699-1)/2) ≠ 1 :=
      @power_ne_one 100395815699 2 ((100395815699-1)/2) [true,false,false,true,false,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 100395815699)^((100395815699-1)/113) ≠ 1 :=
      @power_ne_one 100395815699 2 ((100395815699-1)/113) [false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h587 : (2 : ZMod 100395815699)^((100395815699-1)/587) ≠ 1 :=
      @power_ne_one 100395815699 2 ((100395815699-1)/587) [false,true,true,false,true,true,true,true,true,false,true,true,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h859 : (2 : ZMod 100395815699)^((100395815699-1)/859) ≠ 1 :=
      @power_ne_one 100395815699 2 ((100395815699-1)/859) [false,true,true,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h881 : (2 : ZMod 100395815699)^((100395815699-1)/881) ≠ 1 :=
      @power_ne_one 100395815699 2 ((100395815699-1)/881) [false,true,false,false,true,true,false,false,true,true,true,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime113,h113,prime587,h587,prime859,h859,prime881,h881,True.intro⟩

theorem prime100395819977 : Nat.Prime 100395819977 := by
  apply prime_of_checked 100395819977 3 [2,2,2,41,1361,224897] (by decide +kernel)
  · exact @power_one 100395819977 3 (100395819977-1) [false,false,false,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100395819977)^((100395819977-1)/2) ≠ 1 :=
      @power_ne_one 100395819977 3 ((100395819977-1)/2) [false,false,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 100395819977)^((100395819977-1)/41) ≠ 1 :=
      @power_ne_one 100395819977 3 ((100395819977-1)/41) [false,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1361 : (3 : ZMod 100395819977)^((100395819977-1)/1361) ≠ 1 :=
      @power_ne_one 100395819977 3 ((100395819977-1)/1361) [false,false,false,true,false,false,true,false,true,false,true,false,true,false,false,true,true,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h224897 : (3 : ZMod 100395819977)^((100395819977-1)/224897) ≠ 1 :=
      @power_ne_one 100395819977 3 ((100395819977-1)/224897) [false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime41,h41,prime1361,h1361,prime224897,h224897,True.intro⟩

theorem prime100395820451 : Nat.Prime 100395820451 := by
  apply prime_of_checked 100395820451 2 [2,5,5,19,105679811] (by decide +kernel)
  · exact @power_one 100395820451 2 (100395820451-1) [false,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100395820451)^((100395820451-1)/2) ≠ 1 :=
      @power_ne_one 100395820451 2 ((100395820451-1)/2) [true,false,false,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 100395820451)^((100395820451-1)/5) ≠ 1 :=
      @power_ne_one 100395820451 2 ((100395820451-1)/5) [false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 100395820451)^((100395820451-1)/19) ≠ 1 :=
      @power_ne_one 100395820451 2 ((100395820451-1)/19) [false,true,true,false,true,false,false,false,false,false,true,true,false,false,true,false,true,true,false,false,true,true,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h105679811 : (2 : ZMod 100395820451)^((100395820451-1)/105679811) ≠ 1 :=
      @power_ne_one 100395820451 2 ((100395820451-1)/105679811) [false,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime19,h19,prime105679811,h105679811,True.intro⟩

theorem prime100395820867 : Nat.Prime 100395820867 := by
  apply prime_of_checked 100395820867 2 [2,3,11,71,21424631] (by decide +kernel)
  · exact @power_one 100395820867 2 (100395820867-1) [false,true,false,false,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100395820867)^((100395820867-1)/2) ≠ 1 :=
      @power_ne_one 100395820867 2 ((100395820867-1)/2) [true,false,false,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 100395820867)^((100395820867-1)/3) ≠ 1 :=
      @power_ne_one 100395820867 2 ((100395820867-1)/3) [false,true,true,false,true,false,false,false,true,false,true,true,false,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 100395820867)^((100395820867-1)/11) ≠ 1 :=
      @power_ne_one 100395820867 2 ((100395820867-1)/11) [false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 100395820867)^((100395820867-1)/71) ≠ 1 :=
      @power_ne_one 100395820867 2 ((100395820867-1)/71) [false,true,true,true,false,true,false,true,true,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21424631 : (2 : ZMod 100395820867)^((100395820867-1)/21424631) ≠ 1 :=
      @power_ne_one 100395820867 2 ((100395820867-1)/21424631) [false,true,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime71,h71,prime21424631,h21424631,True.intro⟩

theorem prime100395821011 : Nat.Prime 100395821011 := by
  apply prime_of_checked 100395821011 3 [2,3,5,17,196854551] (by decide +kernel)
  · exact @power_one 100395821011 3 (100395821011-1) [false,true,false,false,true,false,true,true,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100395821011)^((100395821011-1)/2) ≠ 1 :=
      @power_ne_one 100395821011 3 ((100395821011-1)/2) [true,false,false,true,false,true,true,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 100395821011)^((100395821011-1)/3) ≠ 1 :=
      @power_ne_one 100395821011 3 ((100395821011-1)/3) [false,true,true,false,false,false,true,false,true,false,true,true,false,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 100395821011)^((100395821011-1)/5) ≠ 1 :=
      @power_ne_one 100395821011 3 ((100395821011-1)/5) [false,true,false,true,false,true,false,false,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 100395821011)^((100395821011-1)/17) ≠ 1 :=
      @power_ne_one 100395821011 3 ((100395821011-1)/17) [false,true,false,false,true,true,false,true,false,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h196854551 : (3 : ZMod 100395821011)^((100395821011-1)/196854551) ≠ 1 :=
      @power_ne_one 100395821011 3 ((100395821011-1)/196854551) [false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime17,h17,prime196854551,h196854551,True.intro⟩

theorem prime100395822019 : Nat.Prime 100395822019 := by
  apply prime_of_checked 100395822019 3 [2,3,59,283604017] (by decide +kernel)
  · exact @power_one 100395822019 3 (100395822019-1) [false,true,false,false,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100395822019)^((100395822019-1)/2) ≠ 1 :=
      @power_ne_one 100395822019 3 ((100395822019-1)/2) [true,false,false,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 100395822019)^((100395822019-1)/3) ≠ 1 :=
      @power_ne_one 100395822019 3 ((100395822019-1)/3) [false,true,true,false,true,false,false,true,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (3 : ZMod 100395822019)^((100395822019-1)/59) ≠ 1 :=
      @power_ne_one 100395822019 3 ((100395822019-1)/59) [false,true,true,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h283604017 : (3 : ZMod 100395822019)^((100395822019-1)/283604017) ≠ 1 :=
      @power_ne_one 100395822019 3 ((100395822019-1)/283604017) [false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime59,h59,prime283604017,h283604017,True.intro⟩

theorem prime100395822479 : Nat.Prime 100395822479 := by
  apply prime_of_checked 100395822479 7 [2,7,113,63461329] (by decide +kernel)
  · exact @power_one 100395822479 7 (100395822479-1) [false,true,true,true,false,false,false,true,true,false,true,true,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 100395822479)^((100395822479-1)/2) ≠ 1 :=
      @power_ne_one 100395822479 7 ((100395822479-1)/2) [true,true,true,false,false,false,true,true,false,true,true,false,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 100395822479)^((100395822479-1)/7) ≠ 1 :=
      @power_ne_one 100395822479 7 ((100395822479-1)/7) [false,true,false,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h113 : (7 : ZMod 100395822479)^((100395822479-1)/113) ≠ 1 :=
      @power_ne_one 100395822479 7 ((100395822479-1)/113) [false,true,true,true,false,true,true,false,true,false,true,true,false,false,true,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h63461329 : (7 : ZMod 100395822479)^((100395822479-1)/63461329) ≠ 1 :=
      @power_ne_one 100395822479 7 ((100395822479-1)/63461329) [false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime113,h113,prime63461329,h63461329,True.intro⟩

theorem prime100395823519 : Nat.Prime 100395823519 := by
  apply prime_of_checked 100395823519 3 [2,3,3,3,22973,80929] (by decide +kernel)
  · exact @power_one 100395823519 3 (100395823519-1) [false,true,true,true,true,false,false,true,true,false,false,false,true,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100395823519)^((100395823519-1)/2) ≠ 1 :=
      @power_ne_one 100395823519 3 ((100395823519-1)/2) [true,true,true,true,false,false,true,true,false,false,false,true,true,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 100395823519)^((100395823519-1)/3) ≠ 1 :=
      @power_ne_one 100395823519 3 ((100395823519-1)/3) [false,true,false,true,false,false,false,true,false,false,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h22973 : (3 : ZMod 100395823519)^((100395823519-1)/22973) ≠ 1 :=
      @power_ne_one 100395823519 3 ((100395823519-1)/22973) [false,true,true,false,true,true,true,true,false,true,true,true,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h80929 : (3 : ZMod 100395823519)^((100395823519-1)/80929) ≠ 1 :=
      @power_ne_one 100395823519 3 ((100395823519-1)/80929) [false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime22973,h22973,prime80929,h80929,True.intro⟩

end A154258.ThreePrime316853
