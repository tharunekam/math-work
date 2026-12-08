import Mathlib
import ThreePrime327583C9
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime327583
open A154258.KernelPratt

theorem prime101413956979 : Nat.Prime 101413956979 := by
  apply prime_of_checked 101413956979 2 [2,3,3,5634108721] (by decide +kernel)
  · exact @power_one 101413956979 2 (101413956979-1) [false,true,false,false,true,true,true,false,true,false,true,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 101413956979)^((101413956979-1)/2) ≠ 1 :=
      @power_ne_one 101413956979 2 ((101413956979-1)/2) [true,false,false,true,true,true,false,true,false,true,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 101413956979)^((101413956979-1)/3) ≠ 1 :=
      @power_ne_one 101413956979 2 ((101413956979-1)/3) [false,true,true,false,false,true,false,false,true,true,true,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5634108721 : (2 : ZMod 101413956979)^((101413956979-1)/5634108721) ≠ 1 :=
      @power_ne_one 101413956979 2 ((101413956979-1)/5634108721) [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5634108721,h5634108721,True.intro⟩

theorem prime101678346697 : Nat.Prime 101678346697 := by
  apply prime_of_checked 101678346697 5 [2,2,2,3,383,11061613] (by decide +kernel)
  · exact @power_one 101678346697 5 (101678346697-1) [false,false,false,true,false,false,true,true,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 101678346697)^((101678346697-1)/2) ≠ 1 :=
      @power_ne_one 101678346697 5 ((101678346697-1)/2) [false,false,true,false,false,true,true,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 101678346697)^((101678346697-1)/3) ≠ 1 :=
      @power_ne_one 101678346697 5 ((101678346697-1)/3) [false,false,false,true,true,false,false,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h383 : (5 : ZMod 101678346697)^((101678346697-1)/383) ≠ 1 :=
      @power_ne_one 101678346697 5 ((101678346697-1)/383) [false,false,false,true,true,true,false,false,false,true,false,false,false,true,true,true,false,true,false,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11061613 : (5 : ZMod 101678346697)^((101678346697-1)/11061613) ≠ 1 :=
      @power_ne_one 101678346697 5 ((101678346697-1)/11061613) [false,false,false,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime383,h383,prime11061613,h11061613,True.intro⟩

theorem prime101681674873 : Nat.Prime 101681674873 := by
  apply prime_of_checked 101681674873 5 [2,2,2,3,58657,72229] (by decide +kernel)
  · exact @power_one 101681674873 5 (101681674873-1) [false,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 101681674873)^((101681674873-1)/2) ≠ 1 :=
      @power_ne_one 101681674873 5 ((101681674873-1)/2) [false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 101681674873)^((101681674873-1)/3) ≠ 1 :=
      @power_ne_one 101681674873 5 ((101681674873-1)/3) [false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h58657 : (5 : ZMod 101681674873)^((101681674873-1)/58657) ≠ 1 :=
      @power_ne_one 101681674873 5 ((101681674873-1)/58657) [false,false,false,true,true,true,true,false,true,true,false,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h72229 : (5 : ZMod 101681674873)^((101681674873-1)/72229) ≠ 1 :=
      @power_ne_one 101681674873 5 ((101681674873-1)/72229) [false,false,false,true,true,false,false,false,true,true,false,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime58657,h58657,prime72229,h72229,True.intro⟩

theorem prime101681868707 : Nat.Prime 101681868707 := by
  apply prime_of_checked 101681868707 2 [2,11,20147,229409] (by decide +kernel)
  · exact @power_one 101681868707 2 (101681868707-1) [false,true,false,false,false,true,false,true,true,true,true,true,false,true,false,false,false,true,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 101681868707)^((101681868707-1)/2) ≠ 1 :=
      @power_ne_one 101681868707 2 ((101681868707-1)/2) [true,false,false,false,true,false,true,true,true,true,true,false,true,false,false,false,true,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 101681868707)^((101681868707-1)/11) ≠ 1 :=
      @power_ne_one 101681868707 2 ((101681868707-1)/11) [false,true,true,false,false,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,true,true,true,true,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h20147 : (2 : ZMod 101681868707)^((101681868707-1)/20147) ≠ 1 :=
      @power_ne_one 101681868707 2 ((101681868707-1)/20147) [false,true,true,false,true,false,true,true,false,true,false,false,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h229409 : (2 : ZMod 101681868707)^((101681868707-1)/229409) ≠ 1 :=
      @power_ne_one 101681868707 2 ((101681868707-1)/229409) [false,true,false,false,false,true,true,false,true,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime20147,h20147,prime229409,h229409,True.intro⟩

theorem prime101681871259 : Nat.Prime 101681871259 := by
  apply prime_of_checked 101681871259 2 [2,3,11,73,97,217573] (by decide +kernel)
  · exact @power_one 101681871259 2 (101681871259-1) [false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,true,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 101681871259)^((101681871259-1)/2) ≠ 1 :=
      @power_ne_one 101681871259 2 ((101681871259-1)/2) [true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,true,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 101681871259)^((101681871259-1)/3) ≠ 1 :=
      @power_ne_one 101681871259 2 ((101681871259-1)/3) [false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,true,true,false,false,false,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 101681871259)^((101681871259-1)/11) ≠ 1 :=
      @power_ne_one 101681871259 2 ((101681871259-1)/11) [false,true,true,true,false,false,false,false,true,true,false,true,false,false,true,false,true,false,false,true,true,true,true,true,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (2 : ZMod 101681871259)^((101681871259-1)/73) ≠ 1 :=
      @power_ne_one 101681871259 2 ((101681871259-1)/73) [false,true,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 101681871259)^((101681871259-1)/97) ≠ 1 :=
      @power_ne_one 101681871259 2 ((101681871259-1)/97) [false,true,false,true,true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,true,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h217573 : (2 : ZMod 101681871259)^((101681871259-1)/217573) ≠ 1 :=
      @power_ne_one 101681871259 2 ((101681871259-1)/217573) [false,true,false,false,true,false,false,true,true,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime73,h73,prime97,h97,prime217573,h217573,True.intro⟩

theorem prime105121542299 : Nat.Prime 105121542299 := by
  apply prime_of_checked 105121542299 2 [2,83,1913,331031] (by decide +kernel)
  · exact @power_one 105121542299 2 (105121542299-1) [false,true,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,true,false,true,true,false,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 105121542299)^((105121542299-1)/2) ≠ 1 :=
      @power_ne_one 105121542299 2 ((105121542299-1)/2) [true,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,true,false,true,true,false,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 105121542299)^((105121542299-1)/83) ≠ 1 :=
      @power_ne_one 105121542299 2 ((105121542299-1)/83) [false,true,true,true,true,true,false,true,true,false,false,false,false,true,false,true,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1913 : (2 : ZMod 105121542299)^((105121542299-1)/1913) ≠ 1 :=
      @power_ne_one 105121542299 2 ((105121542299-1)/1913) [false,true,false,true,false,true,true,true,false,false,true,true,true,true,true,false,false,true,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h331031 : (2 : ZMod 105121542299)^((105121542299-1)/331031) ≠ 1 :=
      @power_ne_one 105121542299 2 ((105121542299-1)/331031) [false,true,true,false,true,true,true,false,false,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime83,h83,prime1913,h1913,prime331031,h331031,True.intro⟩

theorem prime105151403003 : Nat.Prime 105151403003 := by
  apply prime_of_checked 105151403003 2 [2,31,1695990371] (by decide +kernel)
  · exact @power_one 105151403003 2 (105151403003-1) [false,true,false,true,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 105151403003)^((105151403003-1)/2) ≠ 1 :=
      @power_ne_one 105151403003 2 ((105151403003-1)/2) [true,false,true,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 105151403003)^((105151403003-1)/31) ≠ 1 :=
      @power_ne_one 105151403003 2 ((105151403003-1)/31) [false,true,true,false,false,false,true,true,false,false,true,false,false,false,false,true,true,false,true,true,false,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1695990371 : (2 : ZMod 105151403003)^((105151403003-1)/1695990371) ≠ 1 :=
      @power_ne_one 105151403003 2 ((105151403003-1)/1695990371) [false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime31,h31,prime1695990371,h1695990371,True.intro⟩

theorem prime105154927589 : Nat.Prime 105154927589 := by
  apply prime_of_checked 105154927589 2 [2,2,47381,554837] (by decide +kernel)
  · exact @power_one 105154927589 2 (105154927589-1) [false,false,true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 105154927589)^((105154927589-1)/2) ≠ 1 :=
      @power_ne_one 105154927589 2 ((105154927589-1)/2) [false,true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47381 : (2 : ZMod 105154927589)^((105154927589-1)/47381) ≠ 1 :=
      @power_ne_one 105154927589 2 ((105154927589-1)/47381) [false,false,true,false,true,false,true,false,true,false,true,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h554837 : (2 : ZMod 105154927589)^((105154927589-1)/554837) ≠ 1 :=
      @power_ne_one 105154927589 2 ((105154927589-1)/554837) [false,false,true,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime47381,h47381,prime554837,h554837,True.intro⟩

theorem prime105158452183 : Nat.Prime 105158452183 := by
  apply prime_of_checked 105158452183 5 [2,3,7,19,3779,34871] (by decide +kernel)
  · exact @power_one 105158452183 5 (105158452183-1) [false,true,true,false,true,false,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 105158452183)^((105158452183-1)/2) ≠ 1 :=
      @power_ne_one 105158452183 5 ((105158452183-1)/2) [true,true,false,true,false,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 105158452183)^((105158452183-1)/3) ≠ 1 :=
      @power_ne_one 105158452183 5 ((105158452183-1)/3) [false,true,false,false,true,true,true,true,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 105158452183)^((105158452183-1)/7) ≠ 1 :=
      @power_ne_one 105158452183 5 ((105158452183-1)/7) [false,true,false,true,true,true,true,true,true,true,false,true,true,true,false,false,true,true,false,true,false,true,true,false,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 105158452183)^((105158452183-1)/19) ≠ 1 :=
      @power_ne_one 105158452183 5 ((105158452183-1)/19) [false,true,false,false,true,false,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,true,true,true,true,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3779 : (5 : ZMod 105158452183)^((105158452183-1)/3779) ≠ 1 :=
      @power_ne_one 105158452183 5 ((105158452183-1)/3779) [false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h34871 : (5 : ZMod 105158452183)^((105158452183-1)/34871) ≠ 1 :=
      @power_ne_one 105158452183 5 ((105158452183-1)/34871) [false,true,false,true,true,false,true,true,true,true,false,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime19,h19,prime3779,h3779,prime34871,h34871,True.intro⟩

theorem prime105160629481 : Nat.Prime 105160629481 := by
  apply prime_of_checked 105160629481 7 [2,2,2,3,5,876338579] (by decide +kernel)
  · exact @power_one 105160629481 7 (105160629481-1) [false,false,false,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 105160629481)^((105160629481-1)/2) ≠ 1 :=
      @power_ne_one 105160629481 7 ((105160629481-1)/2) [false,false,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 105160629481)^((105160629481-1)/3) ≠ 1 :=
      @power_ne_one 105160629481 7 ((105160629481-1)/3) [false,false,false,true,true,true,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true,false,true,false,true,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 105160629481)^((105160629481-1)/5) ≠ 1 :=
      @power_ne_one 105160629481 7 ((105160629481-1)/5) [false,false,false,true,false,false,true,true,true,false,true,false,false,false,true,true,false,false,true,true,true,false,false,true,true,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h876338579 : (7 : ZMod 105160629481)^((105160629481-1)/876338579) ≠ 1 :=
      @power_ne_one 105160629481 7 ((105160629481-1)/876338579) [false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime876338579,h876338579,True.intro⟩

theorem prime105354495073 : Nat.Prime 105354495073 := by
  apply prime_of_checked 105354495073 5 [2,2,2,2,2,3,3,3,59,449,4603] (by decide +kernel)
  · exact @power_one 105354495073 5 (105354495073-1) [false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 105354495073)^((105354495073-1)/2) ≠ 1 :=
      @power_ne_one 105354495073 5 ((105354495073-1)/2) [false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 105354495073)^((105354495073-1)/3) ≠ 1 :=
      @power_ne_one 105354495073 5 ((105354495073-1)/3) [false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (5 : ZMod 105354495073)^((105354495073-1)/59) ≠ 1 :=
      @power_ne_one 105354495073 5 ((105354495073-1)/59) [false,false,false,false,false,true,false,false,true,true,true,false,false,true,false,false,true,true,true,true,false,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h449 : (5 : ZMod 105354495073)^((105354495073-1)/449) ≠ 1 :=
      @power_ne_one 105354495073 5 ((105354495073-1)/449) [false,false,false,false,false,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4603 : (5 : ZMod 105354495073)^((105354495073-1)/4603) ≠ 1 :=
      @power_ne_one 105354495073 5 ((105354495073-1)/4603) [false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime59,h59,prime449,h449,prime4603,h4603,True.intro⟩

theorem prime105474308833 : Nat.Prime 105474308833 := by
  apply prime_of_checked 105474308833 5 [2,2,2,2,2,3,3,366230239] (by decide +kernel)
  · exact @power_one 105474308833 5 (105474308833-1) [false,false,false,false,false,true,true,true,false,true,false,true,true,true,false,false,false,true,false,false,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 105474308833)^((105474308833-1)/2) ≠ 1 :=
      @power_ne_one 105474308833 5 ((105474308833-1)/2) [false,false,false,false,true,true,true,false,true,false,true,true,true,false,false,false,true,false,false,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 105474308833)^((105474308833-1)/3) ≠ 1 :=
      @power_ne_one 105474308833 5 ((105474308833-1)/3) [false,false,false,false,false,true,false,true,true,true,false,false,true,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h366230239 : (5 : ZMod 105474308833)^((105474308833-1)/366230239) ≠ 1 :=
      @power_ne_one 105474308833 5 ((105474308833-1)/366230239) [false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime366230239,h366230239,True.intro⟩

theorem prime106173168337 : Nat.Prime 106173168337 := by
  apply prime_of_checked 106173168337 10 [2,2,2,2,3,3,3,3,81923741] (by decide +kernel)
  · exact @power_one 106173168337 10 (106173168337-1) [false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,true,true,false,false,true,false,true,true,false,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 106173168337)^((106173168337-1)/2) ≠ 1 :=
      @power_ne_one 106173168337 10 ((106173168337-1)/2) [false,false,false,true,false,true,true,false,true,false,true,true,true,true,true,true,false,false,true,false,true,true,false,false,false,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 106173168337)^((106173168337-1)/3) ≠ 1 :=
      @power_ne_one 106173168337 10 ((106173168337-1)/3) [false,false,false,false,true,true,true,true,false,false,false,true,false,true,false,true,false,false,false,true,true,true,true,false,true,false,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h81923741 : (10 : ZMod 106173168337)^((106173168337-1)/81923741) ≠ 1 :=
      @power_ne_one 106173168337 10 ((106173168337-1)/81923741) [false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime81923741,h81923741,True.intro⟩

theorem prime106489395659 : Nat.Prime 106489395659 := by
  apply prime_of_checked 106489395659 2 [2,4129,12895301] (by decide +kernel)
  · exact @power_one 106489395659 2 (106489395659-1) [false,true,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 106489395659)^((106489395659-1)/2) ≠ 1 :=
      @power_ne_one 106489395659 2 ((106489395659-1)/2) [true,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4129 : (2 : ZMod 106489395659)^((106489395659-1)/4129) ≠ 1 :=
      @power_ne_one 106489395659 2 ((106489395659-1)/4129) [false,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12895301 : (2 : ZMod 106489395659)^((106489395659-1)/12895301) ≠ 1 :=
      @power_ne_one 106489395659 2 ((106489395659-1)/12895301) [false,true,false,false,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime4129,h4129,prime12895301,h12895301,True.intro⟩

theorem prime106489395667 : Nat.Prime 106489395667 := by
  apply prime_of_checked 106489395667 5 [2,3,3,17,857,406073] (by decide +kernel)
  · exact @power_one 106489395667 5 (106489395667-1) [false,true,false,false,true,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 106489395667)^((106489395667-1)/2) ≠ 1 :=
      @power_ne_one 106489395667 5 ((106489395667-1)/2) [true,false,false,true,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 106489395667)^((106489395667-1)/3) ≠ 1 :=
      @power_ne_one 106489395667 5 ((106489395667-1)/3) [false,true,true,false,false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 106489395667)^((106489395667-1)/17) ≠ 1 :=
      @power_ne_one 106489395667 5 ((106489395667-1)/17) [false,true,false,false,true,true,false,true,false,true,true,true,false,false,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h857 : (5 : ZMod 106489395667)^((106489395667-1)/857) ≠ 1 :=
      @power_ne_one 106489395667 5 ((106489395667-1)/857) [false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h406073 : (5 : ZMod 106489395667)^((106489395667-1)/406073) ≠ 1 :=
      @power_ne_one 106489395667 5 ((106489395667-1)/406073) [false,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime17,h17,prime857,h857,prime406073,h406073,True.intro⟩

theorem prime106602536111 : Nat.Prime 106602536111 := by
  apply prime_of_checked 106602536111 7 [2,5,7,1522893373] (by decide +kernel)
  · exact @power_one 106602536111 7 (106602536111-1) [false,true,true,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 106602536111)^((106602536111-1)/2) ≠ 1 :=
      @power_ne_one 106602536111 7 ((106602536111-1)/2) [true,true,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 106602536111)^((106602536111-1)/5) ≠ 1 :=
      @power_ne_one 106602536111 7 ((106602536111-1)/5) [false,true,true,false,true,false,true,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 106602536111)^((106602536111-1)/7) ≠ 1 :=
      @power_ne_one 106602536111 7 ((106602536111-1)/7) [false,true,false,false,false,true,true,false,false,true,true,false,true,false,false,false,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1522893373 : (7 : ZMod 106602536111)^((106602536111-1)/1522893373) ≠ 1 :=
      @power_ne_one 106602536111 7 ((106602536111-1)/1522893373) [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime1522893373,h1522893373,True.intro⟩

theorem prime106609192423 : Nat.Prime 106609192423 := by
  apply prime_of_checked 106609192423 3 [2,3,17,4231,247031] (by decide +kernel)
  · exact @power_one 106609192423 3 (106609192423-1) [false,true,true,false,false,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 106609192423)^((106609192423-1)/2) ≠ 1 :=
      @power_ne_one 106609192423 3 ((106609192423-1)/2) [true,true,false,false,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 106609192423)^((106609192423-1)/3) ≠ 1 :=
      @power_ne_one 106609192423 3 ((106609192423-1)/3) [false,true,false,false,false,true,false,true,false,false,true,false,false,true,true,false,false,true,false,false,false,true,false,false,false,true,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 106609192423)^((106609192423-1)/17) ≠ 1 :=
      @power_ne_one 106609192423 3 ((106609192423-1)/17) [false,true,true,false,false,false,false,true,true,false,true,false,true,false,true,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h4231 : (3 : ZMod 106609192423)^((106609192423-1)/4231) ≠ 1 :=
      @power_ne_one 106609192423 3 ((106609192423-1)/4231) [false,true,false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h247031 : (3 : ZMod 106609192423)^((106609192423-1)/247031) ≠ 1 :=
      @power_ne_one 106609192423 3 ((106609192423-1)/247031) [false,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime4231,h4231,prime247031,h247031,True.intro⟩

theorem prime106729028083 : Nat.Prime 106729028083 := by
  apply prime_of_checked 106729028083 3 [2,3,3,3,3,658821161] (by decide +kernel)
  · exact @power_one 106729028083 3 (106729028083-1) [false,true,false,false,true,true,true,true,true,false,false,true,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 106729028083)^((106729028083-1)/2) ≠ 1 :=
      @power_ne_one 106729028083 3 ((106729028083-1)/2) [true,false,false,true,true,true,true,true,false,false,true,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 106729028083)^((106729028083-1)/3) ≠ 1 :=
      @power_ne_one 106729028083 3 ((106729028083-1)/3) [false,true,true,false,false,true,false,true,false,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h658821161 : (3 : ZMod 106729028083)^((106729028083-1)/658821161) ≠ 1 :=
      @power_ne_one 106729028083 3 ((106729028083-1)/658821161) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime658821161,h658821161,True.intro⟩

theorem prime106757312539 : Nat.Prime 106757312539 := by
  apply prime_of_checked 106757312539 2 [2,3,17,557,1879067] (by decide +kernel)
  · exact @power_one 106757312539 2 (106757312539-1) [false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 106757312539)^((106757312539-1)/2) ≠ 1 :=
      @power_ne_one 106757312539 2 ((106757312539-1)/2) [true,false,true,true,false,false,false,false,false,false,false,true,false,true,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 106757312539)^((106757312539-1)/3) ≠ 1 :=
      @power_ne_one 106757312539 2 ((106757312539-1)/3) [false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true,true,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 106757312539)^((106757312539-1)/17) ≠ 1 :=
      @power_ne_one 106757312539 2 ((106757312539-1)/17) [false,true,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h557 : (2 : ZMod 106757312539)^((106757312539-1)/557) ≠ 1 :=
      @power_ne_one 106757312539 2 ((106757312539-1)/557) [false,true,false,false,false,false,true,true,false,true,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1879067 : (2 : ZMod 106757312539)^((106757312539-1)/1879067) ≠ 1 :=
      @power_ne_one 106757312539 2 ((106757312539-1)/1879067) [false,true,true,true,false,true,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime557,h557,prime1879067,h1879067,True.intro⟩

theorem prime106933696393 : Nat.Prime 106933696393 := by
  apply prime_of_checked 106933696393 5 [2,2,2,3,4455570683] (by decide +kernel)
  · exact @power_one 106933696393 5 (106933696393-1) [false,false,false,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 106933696393)^((106933696393-1)/2) ≠ 1 :=
      @power_ne_one 106933696393 5 ((106933696393-1)/2) [false,false,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 106933696393)^((106933696393-1)/3) ≠ 1 :=
      @power_ne_one 106933696393 5 ((106933696393-1)/3) [false,false,false,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4455570683 : (5 : ZMod 106933696393)^((106933696393-1)/4455570683) ≠ 1 :=
      @power_ne_one 106933696393 5 ((106933696393-1)/4455570683) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime4455570683,h4455570683,True.intro⟩

theorem prime106933696409 : Nat.Prime 106933696409 := by
  apply prime_of_checked 106933696409 3 [2,2,2,7,11,179,969797] (by decide +kernel)
  · exact @power_one 106933696409 3 (106933696409-1) [false,false,false,true,true,false,false,true,true,true,true,false,true,true,false,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 106933696409)^((106933696409-1)/2) ≠ 1 :=
      @power_ne_one 106933696409 3 ((106933696409-1)/2) [false,false,true,true,false,false,true,true,true,true,false,true,true,false,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 106933696409)^((106933696409-1)/7) ≠ 1 :=
      @power_ne_one 106933696409 3 ((106933696409-1)/7) [false,false,false,true,false,true,false,true,true,false,true,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 106933696409)^((106933696409-1)/11) ≠ 1 :=
      @power_ne_one 106933696409 3 ((106933696409-1)/11) [false,false,false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (3 : ZMod 106933696409)^((106933696409-1)/179) ≠ 1 :=
      @power_ne_one 106933696409 3 ((106933696409-1)/179) [false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,true,true,true,false,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h969797 : (3 : ZMod 106933696409)^((106933696409-1)/969797) ≠ 1 :=
      @power_ne_one 106933696409 3 ((106933696409-1)/969797) [false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime11,h11,prime179,h179,prime969797,h969797,True.intro⟩

theorem prime106996939811 : Nat.Prime 106996939811 := by
  apply prime_of_checked 106996939811 6 [2,5,10699693981] (by decide +kernel)
  · exact @power_one 106996939811 6 (106996939811-1) [false,true,false,false,false,true,false,false,false,false,true,true,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 106996939811)^((106996939811-1)/2) ≠ 1 :=
      @power_ne_one 106996939811 6 ((106996939811-1)/2) [true,false,false,false,true,false,false,false,false,true,true,true,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 106996939811)^((106996939811-1)/5) ≠ 1 :=
      @power_ne_one 106996939811 6 ((106996939811-1)/5) [false,true,false,true,true,true,false,false,true,true,true,true,true,true,false,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10699693981 : (6 : ZMod 106996939811)^((106996939811-1)/10699693981) ≠ 1 :=
      @power_ne_one 106996939811 6 ((106996939811-1)/10699693981) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime10699693981,h10699693981,True.intro⟩

theorem prime106996942337 : Nat.Prime 106996942337 := by
  apply prime_of_checked 106996942337 3 [2,2,2,2,2,2,2,2,2,47,1319,3371] (by decide +kernel)
  · exact @power_one 106996942337 3 (106996942337-1) [false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 106996942337)^((106996942337-1)/2) ≠ 1 :=
      @power_ne_one 106996942337 3 ((106996942337-1)/2) [false,false,false,false,false,false,false,false,true,true,false,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 106996942337)^((106996942337-1)/47) ≠ 1 :=
      @power_ne_one 106996942337 3 ((106996942337-1)/47) [false,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,true,false,false,false,true,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1319 : (3 : ZMod 106996942337)^((106996942337-1)/1319) ≠ 1 :=
      @power_ne_one 106996942337 3 ((106996942337-1)/1319) [false,false,false,false,false,false,false,false,false,true,false,true,false,false,true,true,true,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3371 : (3 : ZMod 106996942337)^((106996942337-1)/3371) ≠ 1 :=
      @power_ne_one 106996942337 3 ((106996942337-1)/3371) [false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime47,h47,prime1319,h1319,prime3371,h3371,True.intro⟩

theorem prime107042704579 : Nat.Prime 107042704579 := by
  apply prime_of_checked 107042704579 2 [2,3,3,3,883,2244929] (by decide +kernel)
  · exact @power_one 107042704579 2 (107042704579-1) [false,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107042704579)^((107042704579-1)/2) ≠ 1 :=
      @power_ne_one 107042704579 2 ((107042704579-1)/2) [true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 107042704579)^((107042704579-1)/3) ≠ 1 :=
      @power_ne_one 107042704579 2 ((107042704579-1)/3) [false,true,true,false,true,false,false,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h883 : (2 : ZMod 107042704579)^((107042704579-1)/883) ≠ 1 :=
      @power_ne_one 107042704579 2 ((107042704579-1)/883) [false,true,true,false,true,true,false,true,true,true,false,false,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2244929 : (2 : ZMod 107042704579)^((107042704579-1)/2244929) ≠ 1 :=
      @power_ne_one 107042704579 2 ((107042704579-1)/2244929) [false,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime883,h883,prime2244929,h2244929,True.intro⟩

theorem prime107042707451 : Nat.Prime 107042707451 := by
  apply prime_of_checked 107042707451 2 [2,5,5,7,7,17,67,89,431] (by decide +kernel)
  · exact @power_one 107042707451 2 (107042707451-1) [false,true,false,true,true,true,true,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107042707451)^((107042707451-1)/2) ≠ 1 :=
      @power_ne_one 107042707451 2 ((107042707451-1)/2) [true,false,true,true,true,true,true,true,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 107042707451)^((107042707451-1)/5) ≠ 1 :=
      @power_ne_one 107042707451 2 ((107042707451-1)/5) [false,true,false,false,true,true,false,false,true,true,false,true,false,true,true,false,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 107042707451)^((107042707451-1)/7) ≠ 1 :=
      @power_ne_one 107042707451 2 ((107042707451-1)/7) [false,true,true,false,true,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,true,true,true,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 107042707451)^((107042707451-1)/17) ≠ 1 :=
      @power_ne_one 107042707451 2 ((107042707451-1)/17) [false,true,false,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 107042707451)^((107042707451-1)/67) ≠ 1 :=
      @power_ne_one 107042707451 2 ((107042707451-1)/67) [false,true,true,true,true,true,true,false,true,false,true,true,true,true,false,false,false,true,false,true,true,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 107042707451)^((107042707451-1)/89) ≠ 1 :=
      @power_ne_one 107042707451 2 ((107042707451-1)/89) [false,true,false,true,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h431 : (2 : ZMod 107042707451)^((107042707451-1)/431) ≠ 1 :=
      @power_ne_one 107042707451 2 ((107042707451-1)/431) [false,true,true,false,false,true,false,false,false,false,false,true,false,true,false,true,true,false,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime7,h7,prime7,h7,prime17,h17,prime67,h67,prime89,h89,prime431,h431,True.intro⟩

theorem prime107042707571 : Nat.Prime 107042707571 := by
  apply prime_of_checked 107042707571 10 [2,5,1217,8795621] (by decide +kernel)
  · exact @power_one 107042707571 10 (107042707571-1) [false,true,false,false,true,true,true,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 107042707571)^((107042707571-1)/2) ≠ 1 :=
      @power_ne_one 107042707571 10 ((107042707571-1)/2) [true,false,false,true,true,true,false,false,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (10 : ZMod 107042707571)^((107042707571-1)/5) ≠ 1 :=
      @power_ne_one 107042707571 10 ((107042707571-1)/5) [false,true,false,true,false,false,true,false,true,true,false,true,false,true,true,false,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1217 : (10 : ZMod 107042707571)^((107042707571-1)/1217) ≠ 1 :=
      @power_ne_one 107042707571 10 ((107042707571-1)/1217) [false,true,false,false,true,true,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h8795621 : (10 : ZMod 107042707571)^((107042707571-1)/8795621) ≠ 1 :=
      @power_ne_one 107042707571 10 ((107042707571-1)/8795621) [false,true,false,true,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime1217,h1217,prime8795621,h8795621,True.intro⟩

theorem prime107145040619 : Nat.Prime 107145040619 := by
  apply prime_of_checked 107145040619 2 [2,7,7,11,99392431] (by decide +kernel)
  · exact @power_one 107145040619 2 (107145040619-1) [false,true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,false,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107145040619)^((107145040619-1)/2) ≠ 1 :=
      @power_ne_one 107145040619 2 ((107145040619-1)/2) [true,false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,true,false,true,false,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 107145040619)^((107145040619-1)/7) ≠ 1 :=
      @power_ne_one 107145040619 2 ((107145040619-1)/7) [false,true,true,false,false,false,true,false,true,true,true,false,false,true,false,true,true,false,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 107145040619)^((107145040619-1)/11) ≠ 1 :=
      @power_ne_one 107145040619 2 ((107145040619-1)/11) [false,true,true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h99392431 : (2 : ZMod 107145040619)^((107145040619-1)/99392431) ≠ 1 :=
      @power_ne_one 107145040619 2 ((107145040619-1)/99392431) [false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime7,h7,prime11,h11,prime99392431,h99392431,True.intro⟩

theorem prime107145041747 : Nat.Prime 107145041747 := by
  apply prime_of_checked 107145041747 2 [2,239,3697,60631] (by decide +kernel)
  · exact @power_one 107145041747 2 (107145041747-1) [false,true,false,false,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 107145041747)^((107145041747-1)/2) ≠ 1 :=
      @power_ne_one 107145041747 2 ((107145041747-1)/2) [true,false,false,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 107145041747)^((107145041747-1)/239) ≠ 1 :=
      @power_ne_one 107145041747 2 ((107145041747-1)/239) [false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3697 : (2 : ZMod 107145041747)^((107145041747-1)/3697) ≠ 1 :=
      @power_ne_one 107145041747 2 ((107145041747-1)/3697) [false,true,false,false,true,true,true,false,true,false,false,true,true,true,false,false,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h60631 : (2 : ZMod 107145041747)^((107145041747-1)/60631) ≠ 1 :=
      @power_ne_one 107145041747 2 ((107145041747-1)/60631) [false,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime239,h239,prime3697,h3697,prime60631,h60631,True.intro⟩

theorem prime107166649159 : Nat.Prime 107166649159 := by
  apply prime_of_checked 107166649159 6 [2,3,3,3,1033,1921169] (by decide +kernel)
  · exact @power_one 107166649159 6 (107166649159-1) [false,true,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 107166649159)^((107166649159-1)/2) ≠ 1 :=
      @power_ne_one 107166649159 6 ((107166649159-1)/2) [true,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 107166649159)^((107166649159-1)/3) ≠ 1 :=
      @power_ne_one 107166649159 6 ((107166649159-1)/3) [false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,false,true,false,true,true,false,false,true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1033 : (6 : ZMod 107166649159)^((107166649159-1)/1033) ≠ 1 :=
      @power_ne_one 107166649159 6 ((107166649159-1)/1033) [false,true,true,false,true,false,false,true,false,true,true,true,true,true,true,true,false,true,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1921169 : (6 : ZMod 107166649159)^((107166649159-1)/1921169) ≠ 1 :=
      @power_ne_one 107166649159 6 ((107166649159-1)/1921169) [false,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime1033,h1033,prime1921169,h1921169,True.intro⟩

theorem prime107185104113 : Nat.Prime 107185104113 := by
  apply prime_of_checked 107185104113 3 [2,2,2,2,41,10949,14923] (by decide +kernel)
  · exact @power_one 107185104113 3 (107185104113-1) [false,false,false,false,true,true,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107185104113)^((107185104113-1)/2) ≠ 1 :=
      @power_ne_one 107185104113 3 ((107185104113-1)/2) [false,false,false,true,true,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 107185104113)^((107185104113-1)/41) ≠ 1 :=
      @power_ne_one 107185104113 3 ((107185104113-1)/41) [false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false,true,false,false,true,false,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h10949 : (3 : ZMod 107185104113)^((107185104113-1)/10949) ≠ 1 :=
      @power_ne_one 107185104113 3 ((107185104113-1)/10949) [false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h14923 : (3 : ZMod 107185104113)^((107185104113-1)/14923) ≠ 1 :=
      @power_ne_one 107185104113 3 ((107185104113-1)/14923) [false,false,false,false,true,false,true,true,false,false,false,true,true,false,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime41,h41,prime10949,h10949,prime14923,h14923,True.intro⟩

theorem prime107190685583 : Nat.Prime 107190685583 := by
  apply prime_of_checked 107190685583 5 [2,17,5281,596983] (by decide +kernel)
  · exact @power_one 107190685583 5 (107190685583-1) [false,true,true,true,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 107190685583)^((107190685583-1)/2) ≠ 1 :=
      @power_ne_one 107190685583 5 ((107190685583-1)/2) [true,true,true,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 107190685583)^((107190685583-1)/17) ≠ 1 :=
      @power_ne_one 107190685583 5 ((107190685583-1)/17) [false,true,true,true,false,true,false,true,false,false,true,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5281 : (5 : ZMod 107190685583)^((107190685583-1)/5281) ≠ 1 :=
      @power_ne_one 107190685583 5 ((107190685583-1)/5281) [false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h596983 : (5 : ZMod 107190685583)^((107190685583-1)/596983) ≠ 1 :=
      @power_ne_one 107190685583 5 ((107190685583-1)/596983) [false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime5281,h5281,prime596983,h596983,True.intro⟩

theorem prime107190685607 : Nat.Prime 107190685607 := by
  apply prime_of_checked 107190685607 5 [2,41,43,30400081] (by decide +kernel)
  · exact @power_one 107190685607 5 (107190685607-1) [false,true,true,false,false,true,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 107190685607)^((107190685607-1)/2) ≠ 1 :=
      @power_ne_one 107190685607 5 ((107190685607-1)/2) [true,true,false,false,true,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 107190685607)^((107190685607-1)/41) ≠ 1 :=
      @power_ne_one 107190685607 5 ((107190685607-1)/41) [false,true,true,false,true,true,false,false,true,true,true,true,false,true,false,true,false,false,true,false,true,false,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 107190685607)^((107190685607-1)/43) ≠ 1 :=
      @power_ne_one 107190685607 5 ((107190685607-1)/43) [false,true,false,false,true,true,true,true,true,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h30400081 : (5 : ZMod 107190685607)^((107190685607-1)/30400081) ≠ 1 :=
      @power_ne_one 107190685607 5 ((107190685607-1)/30400081) [false,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime41,h41,prime43,h43,prime30400081,h30400081,True.intro⟩

theorem prime107190731951 : Nat.Prime 107190731951 := by
  apply prime_of_checked 107190731951 7 [2,5,5,45523,47093] (by decide +kernel)
  · exact @power_one 107190731951 7 (107190731951-1) [false,true,true,true,false,true,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 107190731951)^((107190731951-1)/2) ≠ 1 :=
      @power_ne_one 107190731951 7 ((107190731951-1)/2) [true,true,true,false,true,false,true,false,false,true,false,false,false,true,true,false,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 107190731951)^((107190731951-1)/5) ≠ 1 :=
      @power_ne_one 107190731951 7 ((107190731951-1)/5) [false,true,true,false,true,false,true,false,true,true,true,false,false,true,false,false,false,false,false,false,true,false,true,true,true,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h45523 : (7 : ZMod 107190731951)^((107190731951-1)/45523) ≠ 1 :=
      @power_ne_one 107190731951 7 ((107190731951-1)/45523) [false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47093 : (7 : ZMod 107190731951)^((107190731951-1)/47093) ≠ 1 :=
      @power_ne_one 107190731951 7 ((107190731951-1)/47093) [false,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime45523,h45523,prime47093,h47093,True.intro⟩

theorem prime107190805387 : Nat.Prime 107190805387 := by
  apply prime_of_checked 107190805387 3 [2,3,7,2552162033] (by decide +kernel)
  · exact @power_one 107190805387 3 (107190805387-1) [false,true,false,true,false,false,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107190805387)^((107190805387-1)/2) ≠ 1 :=
      @power_ne_one 107190805387 3 ((107190805387-1)/2) [true,false,true,false,false,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 107190805387)^((107190805387-1)/3) ≠ 1 :=
      @power_ne_one 107190805387 3 ((107190805387-1)/3) [false,true,true,true,false,true,false,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,false,true,true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 107190805387)^((107190805387-1)/7) ≠ 1 :=
      @power_ne_one 107190805387 3 ((107190805387-1)/7) [false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true,false,false,true,true,true,false,true,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2552162033 : (3 : ZMod 107190805387)^((107190805387-1)/2552162033) ≠ 1 :=
      @power_ne_one 107190805387 3 ((107190805387-1)/2552162033) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime2552162033,h2552162033,True.intro⟩

theorem prime107208287741 : Nat.Prime 107208287741 := by
  apply prime_of_checked 107208287741 3 [2,2,5,19,953,296041] (by decide +kernel)
  · exact @power_one 107208287741 3 (107208287741-1) [false,false,true,true,true,true,true,true,true,false,true,false,false,true,false,true,false,false,true,true,true,false,false,false,false,true,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107208287741)^((107208287741-1)/2) ≠ 1 :=
      @power_ne_one 107208287741 3 ((107208287741-1)/2) [false,true,true,true,true,true,true,true,false,true,false,false,true,false,true,false,false,true,true,true,false,false,false,false,true,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 107208287741)^((107208287741-1)/5) ≠ 1 :=
      @power_ne_one 107208287741 3 ((107208287741-1)/5) [false,false,true,true,false,false,true,true,false,true,false,true,true,true,false,true,true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 107208287741)^((107208287741-1)/19) ≠ 1 :=
      @power_ne_one 107208287741 3 ((107208287741-1)/19) [false,false,true,false,true,false,false,true,true,false,false,true,true,false,true,false,false,true,false,false,true,false,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h953 : (3 : ZMod 107208287741)^((107208287741-1)/953) ≠ 1 :=
      @power_ne_one 107208287741 3 ((107208287741-1)/953) [false,false,true,true,true,false,true,true,true,true,false,true,false,false,false,true,false,false,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h296041 : (3 : ZMod 107208287741)^((107208287741-1)/296041) ≠ 1 :=
      @power_ne_one 107208287741 3 ((107208287741-1)/296041) [false,false,true,true,true,false,false,true,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime19,h19,prime953,h953,prime296041,h296041,True.intro⟩

theorem prime107229895153 : Nat.Prime 107229895153 := by
  apply prime_of_checked 107229895153 5 [2,2,2,2,3,2233956149] (by decide +kernel)
  · exact @power_one 107229895153 5 (107229895153-1) [false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 107229895153)^((107229895153-1)/2) ≠ 1 :=
      @power_ne_one 107229895153 5 ((107229895153-1)/2) [false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 107229895153)^((107229895153-1)/3) ≠ 1 :=
      @power_ne_one 107229895153 5 ((107229895153-1)/3) [false,false,false,false,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,false,true,true,true,false,false,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2233956149 : (5 : ZMod 107229895153)^((107229895153-1)/2233956149) ≠ 1 :=
      @power_ne_one 107229895153 5 ((107229895153-1)/2233956149) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime2233956149,h2233956149,True.intro⟩

theorem prime107229895169 : Nat.Prime 107229895169 := by
  apply prime_of_checked 107229895169 6 [2,2,2,2,2,2,2,2,2,11,29,29,22639] (by decide +kernel)
  · exact @power_one 107229895169 6 (107229895169-1) [false,false,false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 107229895169)^((107229895169-1)/2) ≠ 1 :=
      @power_ne_one 107229895169 6 ((107229895169-1)/2) [false,false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 107229895169)^((107229895169-1)/11) ≠ 1 :=
      @power_ne_one 107229895169 6 ((107229895169-1)/11) [false,false,false,false,false,false,false,false,false,true,true,true,false,false,true,false,true,false,false,true,false,false,false,false,true,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (6 : ZMod 107229895169)^((107229895169-1)/29) ≠ 1 :=
      @power_ne_one 107229895169 6 ((107229895169-1)/29) [false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h22639 : (6 : ZMod 107229895169)^((107229895169-1)/22639) ≠ 1 :=
      @power_ne_one 107229895169 6 ((107229895169-1)/22639) [false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime29,h29,prime29,h29,prime22639,h22639,True.intro⟩

theorem prime107244825521 : Nat.Prime 107244825521 := by
  apply prime_of_checked 107244825521 3 [2,2,2,2,5,7,3259,58763] (by decide +kernel)
  · exact @power_one 107244825521 3 (107244825521-1) [false,false,false,false,true,true,false,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107244825521)^((107244825521-1)/2) ≠ 1 :=
      @power_ne_one 107244825521 3 ((107244825521-1)/2) [false,false,false,true,true,false,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 107244825521)^((107244825521-1)/5) ≠ 1 :=
      @power_ne_one 107244825521 3 ((107244825521-1)/5) [false,false,false,false,true,true,true,true,true,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 107244825521)^((107244825521-1)/7) ≠ 1 :=
      @power_ne_one 107244825521 3 ((107244825521-1)/7) [false,false,false,false,true,false,true,true,false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,false,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3259 : (3 : ZMod 107244825521)^((107244825521-1)/3259) ≠ 1 :=
      @power_ne_one 107244825521 3 ((107244825521-1)/3259) [false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h58763 : (3 : ZMod 107244825521)^((107244825521-1)/58763) ≠ 1 :=
      @power_ne_one 107244825521 3 ((107244825521-1)/58763) [false,false,false,false,true,false,false,false,true,false,false,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime7,h7,prime3259,h3259,prime58763,h58763,True.intro⟩

theorem prime107247321641 : Nat.Prime 107247321641 := by
  apply prime_of_checked 107247321641 3 [2,2,2,5,2681183041] (by decide +kernel)
  · exact @power_one 107247321641 3 (107247321641-1) [false,false,false,true,false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 107247321641)^((107247321641-1)/2) ≠ 1 :=
      @power_ne_one 107247321641 3 ((107247321641-1)/2) [false,false,true,false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 107247321641)^((107247321641-1)/5) ≠ 1 :=
      @power_ne_one 107247321641 3 ((107247321641-1)/5) [false,false,false,true,false,false,false,false,false,true,false,true,true,false,true,true,false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2681183041 : (3 : ZMod 107247321641)^((107247321641-1)/2681183041) ≠ 1 :=
      @power_ne_one 107247321641 3 ((107247321641-1)/2681183041) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime2681183041,h2681183041,True.intro⟩

theorem prime107247372889 : Nat.Prime 107247372889 := by
  apply prime_of_checked 107247372889 7 [2,2,2,3,23,29,6699611] (by decide +kernel)
  · exact @power_one 107247372889 7 (107247372889-1) [false,false,false,true,true,false,true,false,false,true,false,true,false,false,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 107247372889)^((107247372889-1)/2) ≠ 1 :=
      @power_ne_one 107247372889 7 ((107247372889-1)/2) [false,false,true,true,false,true,false,false,true,false,true,false,false,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 107247372889)^((107247372889-1)/3) ≠ 1 :=
      @power_ne_one 107247372889 7 ((107247372889-1)/3) [false,false,false,true,false,false,true,true,false,false,false,true,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (7 : ZMod 107247372889)^((107247372889-1)/23) ≠ 1 :=
      @power_ne_one 107247372889 7 ((107247372889-1)/23) [false,false,false,true,false,true,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 107247372889)^((107247372889-1)/29) ≠ 1 :=
      @power_ne_one 107247372889 7 ((107247372889-1)/29) [false,false,false,true,true,true,false,false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6699611 : (7 : ZMod 107247372889)^((107247372889-1)/6699611) ≠ 1 :=
      @power_ne_one 107247372889 7 ((107247372889-1)/6699611) [false,false,false,true,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime23,h23,prime29,h29,prime6699611,h6699611,True.intro⟩

end A154258.ThreePrime327583
