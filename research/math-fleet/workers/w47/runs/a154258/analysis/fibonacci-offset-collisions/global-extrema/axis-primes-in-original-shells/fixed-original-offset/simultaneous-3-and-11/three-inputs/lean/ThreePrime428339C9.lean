import Mathlib
import ThreePrime428339C8
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime428339
open A154258.KernelPratt

theorem prime112232363 : Nat.Prime 112232363 := by
  apply prime_of_checked 112232363 2 [2,11,5101471] (by decide +kernel)
  · exact @power_one 112232363 2 (112232363-1) [false,true,false,true,false,true,false,true,true,true,true,false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 112232363)^((112232363-1)/2) ≠ 1 :=
      @power_ne_one 112232363 2 ((112232363-1)/2) [true,false,true,false,true,false,true,true,true,true,false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 112232363)^((112232363-1)/11) ≠ 1 :=
      @power_ne_one 112232363 2 ((112232363-1)/11) [false,true,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5101471 : (2 : ZMod 112232363)^((112232363-1)/5101471) ≠ 1 :=
      @power_ne_one 112232363 2 ((112232363-1)/5101471) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime5101471,h5101471,True.intro⟩

theorem prime136424467 : Nat.Prime 136424467 := by
  apply prime_of_checked 136424467 2 [2,3,3,3,41,43,1433] (by decide +kernel)
  · exact @power_one 136424467 2 (136424467-1) [false,true,false,false,true,false,false,false,false,false,true,true,false,true,false,true,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 136424467)^((136424467-1)/2) ≠ 1 :=
      @power_ne_one 136424467 2 ((136424467-1)/2) [true,false,false,true,false,false,false,false,false,true,true,false,true,false,true,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 136424467)^((136424467-1)/3) ≠ 1 :=
      @power_ne_one 136424467 2 ((136424467-1)/3) [false,true,true,false,false,false,false,false,false,false,true,false,false,true,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 136424467)^((136424467-1)/41) ≠ 1 :=
      @power_ne_one 136424467 2 ((136424467-1)/41) [false,true,false,false,false,false,true,true,true,false,true,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 136424467)^((136424467-1)/43) ≠ 1 :=
      @power_ne_one 136424467 2 ((136424467-1)/43) [false,true,true,false,true,true,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1433 : (2 : ZMod 136424467)^((136424467-1)/1433) ≠ 1 :=
      @power_ne_one 136424467 2 ((136424467-1)/1433) [false,true,false,false,false,true,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime41,h41,prime43,h43,prime1433,h1433,True.intro⟩

theorem prime147963143 : Nat.Prime 147963143 := by
  apply prime_of_checked 147963143 5 [2,73981571] (by decide +kernel)
  · exact @power_one 147963143 5 (147963143-1) [false,true,true,false,false,false,false,false,true,false,true,true,true,true,false,true,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 147963143)^((147963143-1)/2) ≠ 1 :=
      @power_ne_one 147963143 5 ((147963143-1)/2) [true,true,false,false,false,false,false,true,false,true,true,true,true,false,true,true,false,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73981571 : (5 : ZMod 147963143)^((147963143-1)/73981571) ≠ 1 :=
      @power_ne_one 147963143 5 ((147963143-1)/73981571) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime73981571,h73981571,True.intro⟩

theorem prime176416931 : Nat.Prime 176416931 := by
  apply prime_of_checked 176416931 2 [2,5,17641693] (by decide +kernel)
  · exact @power_one 176416931 2 (176416931-1) [false,true,false,false,false,true,false,true,false,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 176416931)^((176416931-1)/2) ≠ 1 :=
      @power_ne_one 176416931 2 ((176416931-1)/2) [true,false,false,false,true,false,true,false,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 176416931)^((176416931-1)/5) ≠ 1 :=
      @power_ne_one 176416931 2 ((176416931-1)/5) [false,true,false,true,true,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17641693 : (2 : ZMod 176416931)^((176416931-1)/17641693) ≠ 1 :=
      @power_ne_one 176416931 2 ((176416931-1)/17641693) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime17641693,h17641693,True.intro⟩

theorem prime252532123 : Nat.Prime 252532123 := by
  apply prime_of_checked 252532123 2 [2,3,42088687] (by decide +kernel)
  · exact @power_one 252532123 2 (252532123-1) [false,true,false,true,true,false,false,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 252532123)^((252532123-1)/2) ≠ 1 :=
      @power_ne_one 252532123 2 ((252532123-1)/2) [true,false,true,true,false,false,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 252532123)^((252532123-1)/3) ≠ 1 :=
      @power_ne_one 252532123 2 ((252532123-1)/3) [false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h42088687 : (2 : ZMod 252532123)^((252532123-1)/42088687) ≠ 1 :=
      @power_ne_one 252532123 2 ((252532123-1)/42088687) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime42088687,h42088687,True.intro⟩

theorem prime264372187 : Nat.Prime 264372187 := by
  apply prime_of_checked 264372187 2 [2,3,13,89,38083] (by decide +kernel)
  · exact @power_one 264372187 2 (264372187-1) [false,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 264372187)^((264372187-1)/2) ≠ 1 :=
      @power_ne_one 264372187 2 ((264372187-1)/2) [true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 264372187)^((264372187-1)/3) ≠ 1 :=
      @power_ne_one 264372187 2 ((264372187-1)/3) [false,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 264372187)^((264372187-1)/13) ≠ 1 :=
      @power_ne_one 264372187 2 ((264372187-1)/13) [false,true,false,false,false,false,true,true,false,true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 264372187)^((264372187-1)/89) ≠ 1 :=
      @power_ne_one 264372187 2 ((264372187-1)/89) [false,true,false,true,false,true,true,false,true,true,false,false,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h38083 : (2 : ZMod 264372187)^((264372187-1)/38083) ≠ 1 :=
      @power_ne_one 264372187 2 ((264372187-1)/38083) [false,true,true,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime89,h89,prime38083,h38083,True.intro⟩

theorem prime273023419 : Nat.Prime 273023419 := by
  apply prime_of_checked 273023419 2 [2,3,109,229,1823] (by decide +kernel)
  · exact @power_one 273023419 2 (273023419-1) [false,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 273023419)^((273023419-1)/2) ≠ 1 :=
      @power_ne_one 273023419 2 ((273023419-1)/2) [true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 273023419)^((273023419-1)/3) ≠ 1 :=
      @power_ne_one 273023419 2 ((273023419-1)/3) [false,true,true,true,true,true,false,false,true,true,false,true,false,true,false,true,false,false,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h109 : (2 : ZMod 273023419)^((273023419-1)/109) ≠ 1 :=
      @power_ne_one 273023419 2 ((273023419-1)/109) [false,true,false,false,false,true,true,false,false,false,false,true,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h229 : (2 : ZMod 273023419)^((273023419-1)/229) ≠ 1 :=
      @power_ne_one 273023419 2 ((273023419-1)/229) [false,true,false,false,true,true,false,false,true,false,false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1823 : (2 : ZMod 273023419)^((273023419-1)/1823) ≠ 1 :=
      @power_ne_one 273023419 2 ((273023419-1)/1823) [false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime109,h109,prime229,h229,prime1823,h1823,True.intro⟩

theorem prime290305303 : Nat.Prime 290305303 := by
  apply prime_of_checked 290305303 3 [2,3,7,7,987433] (by decide +kernel)
  · exact @power_one 290305303 3 (290305303-1) [false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 290305303)^((290305303-1)/2) ≠ 1 :=
      @power_ne_one 290305303 3 ((290305303-1)/2) [true,true,false,true,false,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 290305303)^((290305303-1)/3) ≠ 1 :=
      @power_ne_one 290305303 3 ((290305303-1)/3) [false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 290305303)^((290305303-1)/7) ≠ 1 :=
      @power_ne_one 290305303 3 ((290305303-1)/7) [false,true,false,true,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h987433 : (3 : ZMod 290305303)^((290305303-1)/987433) ≠ 1 :=
      @power_ne_one 290305303 3 ((290305303-1)/987433) [false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime987433,h987433,True.intro⟩

theorem prime296690101 : Nat.Prime 296690101 := by
  apply prime_of_checked 296690101 2 [2,2,3,5,5,7,7,20183] (by decide +kernel)
  · exact @power_one 296690101 2 (296690101-1) [false,false,true,false,true,true,false,true,true,false,false,false,false,true,false,false,true,true,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 296690101)^((296690101-1)/2) ≠ 1 :=
      @power_ne_one 296690101 2 ((296690101-1)/2) [false,true,false,true,true,false,true,true,false,false,false,false,true,false,false,true,true,true,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 296690101)^((296690101-1)/3) ≠ 1 :=
      @power_ne_one 296690101 2 ((296690101-1)/3) [false,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 296690101)^((296690101-1)/5) ≠ 1 :=
      @power_ne_one 296690101 2 ((296690101-1)/5) [false,false,true,false,false,true,false,false,true,false,true,true,false,true,true,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 296690101)^((296690101-1)/7) ≠ 1 :=
      @power_ne_one 296690101 2 ((296690101-1)/7) [false,false,true,true,false,true,false,true,true,true,false,true,true,true,false,true,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h20183 : (2 : ZMod 296690101)^((296690101-1)/20183) ≠ 1 :=
      @power_ne_one 296690101 2 ((296690101-1)/20183) [false,false,true,true,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime7,h7,prime7,h7,prime20183,h20183,True.intro⟩

theorem prime309922783 : Nat.Prime 309922783 := by
  apply prime_of_checked 309922783 3 [2,3,13,1789,2221] (by decide +kernel)
  · exact @power_one 309922783 3 (309922783-1) [false,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true,false,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 309922783)^((309922783-1)/2) ≠ 1 :=
      @power_ne_one 309922783 3 ((309922783-1)/2) [true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,true,false,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 309922783)^((309922783-1)/3) ≠ 1 :=
      @power_ne_one 309922783 3 ((309922783-1)/3) [false,true,false,true,false,false,true,false,true,false,false,true,true,false,true,false,false,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 309922783)^((309922783-1)/13) ≠ 1 :=
      @power_ne_one 309922783 3 ((309922783-1)/13) [false,true,true,false,true,false,true,true,true,false,true,false,false,false,true,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1789 : (3 : ZMod 309922783)^((309922783-1)/1789) ≠ 1 :=
      @power_ne_one 309922783 3 ((309922783-1)/1789) [false,true,true,false,true,true,false,true,false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2221 : (3 : ZMod 309922783)^((309922783-1)/2221) ≠ 1 :=
      @power_ne_one 309922783 3 ((309922783-1)/2221) [false,true,true,false,true,false,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime13,h13,prime1789,h1789,prime2221,h2221,True.intro⟩

theorem prime324683603 : Nat.Prime 324683603 := by
  apply prime_of_checked 324683603 2 [2,61,2661341] (by decide +kernel)
  · exact @power_one 324683603 2 (324683603-1) [false,true,false,false,true,false,true,false,true,true,true,false,false,false,true,false,false,true,false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 324683603)^((324683603-1)/2) ≠ 1 :=
      @power_ne_one 324683603 2 ((324683603-1)/2) [true,false,false,true,false,true,false,true,true,true,false,false,false,true,false,false,true,false,true,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (2 : ZMod 324683603)^((324683603-1)/61) ≠ 1 :=
      @power_ne_one 324683603 2 ((324683603-1)/61) [false,true,false,true,true,true,false,true,true,true,true,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2661341 : (2 : ZMod 324683603)^((324683603-1)/2661341) ≠ 1 :=
      @power_ne_one 324683603 2 ((324683603-1)/2661341) [false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime61,h61,prime2661341,h2661341,True.intro⟩

theorem prime330094337 : Nat.Prime 330094337 := by
  apply prime_of_checked 330094337 5 [2,2,2,2,2,2,2,2,11,13,71,127] (by decide +kernel)
  · exact @power_one 330094337 5 (330094337-1) [false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 330094337)^((330094337-1)/2) ≠ 1 :=
      @power_ne_one 330094337 5 ((330094337-1)/2) [false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 330094337)^((330094337-1)/11) ≠ 1 :=
      @power_ne_one 330094337 5 ((330094337-1)/11) [false,false,false,false,false,false,false,false,true,false,true,false,false,true,true,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 330094337)^((330094337-1)/13) ≠ 1 :=
      @power_ne_one 330094337 5 ((330094337-1)/13) [false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (5 : ZMod 330094337)^((330094337-1)/71) ≠ 1 :=
      @power_ne_one 330094337 5 ((330094337-1)/71) [false,false,false,false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (5 : ZMod 330094337)^((330094337-1)/127) ≠ 1 :=
      @power_ne_one 330094337 5 ((330094337-1)/127) [false,false,false,false,false,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime13,h13,prime71,h71,prime127,h127,True.intro⟩

theorem prime352833863 : Nat.Prime 352833863 := by
  apply prime_of_checked 352833863 5 [2,176416931] (by decide +kernel)
  · exact @power_one 352833863 5 (352833863-1) [false,true,true,false,false,false,true,false,true,false,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 352833863)^((352833863-1)/2) ≠ 1 :=
      @power_ne_one 352833863 5 ((352833863-1)/2) [true,true,false,false,false,true,false,true,false,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h176416931 : (5 : ZMod 352833863)^((352833863-1)/176416931) ≠ 1 :=
      @power_ne_one 352833863 5 ((352833863-1)/176416931) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime176416931,h176416931,True.intro⟩

theorem prime413524777 : Nat.Prime 413524777 := by
  apply prime_of_checked 413524777 5 [2,2,2,3,7,2461457] (by decide +kernel)
  · exact @power_one 413524777 5 (413524777-1) [false,false,false,true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 413524777)^((413524777-1)/2) ≠ 1 :=
      @power_ne_one 413524777 5 ((413524777-1)/2) [false,false,true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 413524777)^((413524777-1)/3) ≠ 1 :=
      @power_ne_one 413524777 5 ((413524777-1)/3) [false,false,false,true,true,true,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 413524777)^((413524777-1)/7) ≠ 1 :=
      @power_ne_one 413524777 5 ((413524777-1)/7) [false,false,false,true,true,false,false,true,true,false,false,true,false,true,true,false,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2461457 : (5 : ZMod 413524777)^((413524777-1)/2461457) ≠ 1 :=
      @power_ne_one 413524777 5 ((413524777-1)/2461457) [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime2461457,h2461457,True.intro⟩

theorem prime509602271 : Nat.Prime 509602271 := by
  apply prime_of_checked 509602271 29 [2,5,4159,12253] (by decide +kernel)
  · exact @power_one 509602271 29 (509602271-1) [false,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (29 : ZMod 509602271)^((509602271-1)/2) ≠ 1 :=
      @power_ne_one 509602271 29 ((509602271-1)/2) [true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (29 : ZMod 509602271)^((509602271-1)/5) ≠ 1 :=
      @power_ne_one 509602271 29 ((509602271-1)/5) [false,true,true,false,false,false,true,true,false,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4159 : (29 : ZMod 509602271)^((509602271-1)/4159) ≠ 1 :=
      @power_ne_one 509602271 29 ((509602271-1)/4159) [false,true,false,false,false,true,false,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h12253 : (29 : ZMod 509602271)^((509602271-1)/12253) ≠ 1 :=
      @power_ne_one 509602271 29 ((509602271-1)/12253) [false,true,true,false,true,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime4159,h4159,prime12253,h12253,True.intro⟩

theorem prime533355497 : Nat.Prime 533355497 := by
  apply prime_of_checked 533355497 3 [2,2,2,31,131,16417] (by decide +kernel)
  · exact @power_one 533355497 3 (533355497-1) [false,false,false,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 533355497)^((533355497-1)/2) ≠ 1 :=
      @power_ne_one 533355497 3 ((533355497-1)/2) [false,false,true,false,true,true,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 533355497)^((533355497-1)/31) ≠ 1 :=
      @power_ne_one 533355497 3 ((533355497-1)/31) [false,false,false,true,true,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (3 : ZMod 533355497)^((533355497-1)/131) ≠ 1 :=
      @power_ne_one 533355497 3 ((533355497-1)/131) [false,false,false,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h16417 : (3 : ZMod 533355497)^((533355497-1)/16417) ≠ 1 :=
      @power_ne_one 533355497 3 ((533355497-1)/16417) [false,false,false,true,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime31,h31,prime131,h131,prime16417,h16417,True.intro⟩

theorem prime542676773 : Nat.Prime 542676773 := by
  apply prime_of_checked 542676773 2 [2,2,11,11,443,2531] (by decide +kernel)
  · exact @power_one 542676773 2 (542676773-1) [false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 542676773)^((542676773-1)/2) ≠ 1 :=
      @power_ne_one 542676773 2 ((542676773-1)/2) [false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 542676773)^((542676773-1)/11) ≠ 1 :=
      @power_ne_one 542676773 2 ((542676773-1)/11) [false,false,true,true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h443 : (2 : ZMod 542676773)^((542676773-1)/443) ≠ 1 :=
      @power_ne_one 542676773 2 ((542676773-1)/443) [false,false,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2531 : (2 : ZMod 542676773)^((542676773-1)/2531) ≠ 1 :=
      @power_ne_one 542676773 2 ((542676773-1)/2531) [false,false,true,true,false,false,false,true,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime11,h11,prime11,h11,prime443,h443,prime2531,h2531,True.intro⟩

theorem prime545697869 : Nat.Prime 545697869 := by
  apply prime_of_checked 545697869 2 [2,2,136424467] (by decide +kernel)
  · exact @power_one 545697869 2 (545697869-1) [false,false,true,true,false,false,true,false,false,false,false,false,true,true,false,true,false,true,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 545697869)^((545697869-1)/2) ≠ 1 :=
      @power_ne_one 545697869 2 ((545697869-1)/2) [false,true,true,false,false,true,false,false,false,false,false,true,true,false,true,false,true,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h136424467 : (2 : ZMod 545697869)^((545697869-1)/136424467) ≠ 1 :=
      @power_ne_one 545697869 2 ((545697869-1)/136424467) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime136424467,h136424467,True.intro⟩

theorem prime562804577 : Nat.Prime 562804577 := by
  apply prime_of_checked 562804577 3 [2,2,2,2,2,17587643] (by decide +kernel)
  · exact @power_one 562804577 3 (562804577-1) [false,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 562804577)^((562804577-1)/2) ≠ 1 :=
      @power_ne_one 562804577 3 ((562804577-1)/2) [false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17587643 : (3 : ZMod 562804577)^((562804577-1)/17587643) ≠ 1 :=
      @power_ne_one 562804577 3 ((562804577-1)/17587643) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime17587643,h17587643,True.intro⟩

theorem prime705667727 : Nat.Prime 705667727 := by
  apply prime_of_checked 705667727 5 [2,352833863] (by decide +kernel)
  · exact @power_one 705667727 5 (705667727-1) [false,true,true,true,false,false,false,true,false,true,false,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 705667727)^((705667727-1)/2) ≠ 1 :=
      @power_ne_one 705667727 5 ((705667727-1)/2) [true,true,true,false,false,false,true,false,true,false,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h352833863 : (5 : ZMod 705667727)^((705667727-1)/352833863) ≠ 1 :=
      @power_ne_one 705667727 5 ((705667727-1)/352833863) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime352833863,h352833863,True.intro⟩

theorem prime985458191 : Nat.Prime 985458191 := by
  apply prime_of_checked 985458191 7 [2,5,971,101489] (by decide +kernel)
  · exact @power_one 985458191 7 (985458191-1) [false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 985458191)^((985458191-1)/2) ≠ 1 :=
      @power_ne_one 985458191 7 ((985458191-1)/2) [true,true,true,false,false,false,false,false,true,true,false,false,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 985458191)^((985458191-1)/5) ≠ 1 :=
      @power_ne_one 985458191 7 ((985458191-1)/5) [false,true,true,false,true,true,false,false,true,false,false,false,false,true,true,false,true,true,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h971 : (7 : ZMod 985458191)^((985458191-1)/971) ≠ 1 :=
      @power_ne_one 985458191 7 ((985458191-1)/971) [false,true,false,true,false,true,true,false,false,false,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101489 : (7 : ZMod 985458191)^((985458191-1)/101489) ≠ 1 :=
      @power_ne_one 985458191 7 ((985458191-1)/101489) [false,true,true,true,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime971,h971,prime101489,h101489,True.intro⟩

theorem prime990974977 : Nat.Prime 990974977 := by
  apply prime_of_checked 990974977 5 [2,2,2,2,2,2,2,2,2,2,3,322583] (by decide +kernel)
  · exact @power_one 990974977 5 (990974977-1) [false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 990974977)^((990974977-1)/2) ≠ 1 :=
      @power_ne_one 990974977 5 ((990974977-1)/2) [false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 990974977)^((990974977-1)/3) ≠ 1 :=
      @power_ne_one 990974977 5 ((990974977-1)/3) [false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,false,false,false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h322583 : (5 : ZMod 990974977)^((990974977-1)/322583) ≠ 1 :=
      @power_ne_one 990974977 5 ((990974977-1)/322583) [false,false,false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime322583,h322583,True.intro⟩

theorem prime991738499 : Nat.Prime 991738499 := by
  apply prime_of_checked 991738499 2 [2,43,11531843] (by decide +kernel)
  · exact @power_one 991738499 2 (991738499-1) [false,true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,false,true,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 991738499)^((991738499-1)/2) ≠ 1 :=
      @power_ne_one 991738499 2 ((991738499-1)/2) [true,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,false,true,true,true,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 991738499)^((991738499-1)/43) ≠ 1 :=
      @power_ne_one 991738499 2 ((991738499-1)/43) [false,true,true,false,false,false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11531843 : (2 : ZMod 991738499)^((991738499-1)/11531843) ≠ 1 :=
      @power_ne_one 991738499 2 ((991738499-1)/11531843) [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime43,h43,prime11531843,h11531843,True.intro⟩

theorem prime1667944529 : Nat.Prime 1667944529 := by
  apply prime_of_checked 1667944529 3 [2,2,2,2,17,6132149] (by decide +kernel)
  · exact @power_one 1667944529 3 (1667944529-1) [false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 1667944529)^((1667944529-1)/2) ≠ 1 :=
      @power_ne_one 1667944529 3 ((1667944529-1)/2) [false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 1667944529)^((1667944529-1)/17) ≠ 1 :=
      @power_ne_one 1667944529 3 ((1667944529-1)/17) [false,false,false,false,true,false,true,false,true,true,false,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6132149 : (3 : ZMod 1667944529)^((1667944529-1)/6132149) ≠ 1 :=
      @power_ne_one 1667944529 3 ((1667944529-1)/6132149) [false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime6132149,h6132149,True.intro⟩

theorem prime3395452877 : Nat.Prime 3395452877 := by
  apply prime_of_checked 3395452877 2 [2,2,569,1491851] (by decide +kernel)
  · exact @power_one 3395452877 2 (3395452877-1) [false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 3395452877)^((3395452877-1)/2) ≠ 1 :=
      @power_ne_one 3395452877 2 ((3395452877-1)/2) [false,true,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h569 : (2 : ZMod 3395452877)^((3395452877-1)/569) ≠ 1 :=
      @power_ne_one 3395452877 2 ((3395452877-1)/569) [false,false,true,true,false,true,false,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1491851 : (2 : ZMod 3395452877)^((3395452877-1)/1491851) ≠ 1 :=
      @power_ne_one 3395452877 2 ((3395452877-1)/1491851) [false,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime569,h569,prime1491851,h1491851,True.intro⟩

theorem prime4362053393 : Nat.Prime 4362053393 := by
  apply prime_of_checked 4362053393 3 [2,2,2,2,17,61,262901] (by decide +kernel)
  · exact @power_one 4362053393 3 (4362053393-1) [false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 4362053393)^((4362053393-1)/2) ≠ 1 :=
      @power_ne_one 4362053393 3 ((4362053393-1)/2) [false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 4362053393)^((4362053393-1)/17) ≠ 1 :=
      @power_ne_one 4362053393 3 ((4362053393-1)/17) [false,false,false,false,true,false,false,false,false,true,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 4362053393)^((4362053393-1)/61) ≠ 1 :=
      @power_ne_one 4362053393 3 ((4362053393-1)/61) [false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h262901 : (3 : ZMod 4362053393)^((4362053393-1)/262901) ≠ 1 :=
      @power_ne_one 4362053393 3 ((4362053393-1)/262901) [false,false,false,false,true,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime61,h61,prime262901,h262901,True.intro⟩

theorem prime5375662297 : Nat.Prime 5375662297 := by
  apply prime_of_checked 5375662297 10 [2,2,2,3,233,961313] (by decide +kernel)
  · exact @power_one 5375662297 10 (5375662297-1) [false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 5375662297)^((5375662297-1)/2) ≠ 1 :=
      @power_ne_one 5375662297 10 ((5375662297-1)/2) [false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 5375662297)^((5375662297-1)/3) ≠ 1 :=
      @power_ne_one 5375662297 10 ((5375662297-1)/3) [false,false,false,true,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h233 : (10 : ZMod 5375662297)^((5375662297-1)/233) ≠ 1 :=
      @power_ne_one 5375662297 10 ((5375662297-1)/233) [false,false,false,true,true,false,false,false,true,true,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h961313 : (10 : ZMod 5375662297)^((5375662297-1)/961313) ≠ 1 :=
      @power_ne_one 5375662297 10 ((5375662297-1)/961313) [false,false,false,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime233,h233,prime961313,h961313,True.intro⟩

theorem prime6037261159 : Nat.Prime 6037261159 := by
  apply prime_of_checked 6037261159 3 [2,3,103,787,12413] (by decide +kernel)
  · exact @power_one 6037261159 3 (6037261159-1) [false,true,true,false,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 6037261159)^((6037261159-1)/2) ≠ 1 :=
      @power_ne_one 6037261159 3 ((6037261159-1)/2) [true,true,false,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 6037261159)^((6037261159-1)/3) ≠ 1 :=
      @power_ne_one 6037261159 3 ((6037261159-1)/3) [false,true,false,false,false,true,false,false,true,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h103 : (3 : ZMod 6037261159)^((6037261159-1)/103) ≠ 1 :=
      @power_ne_one 6037261159 3 ((6037261159-1)/103) [false,true,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h787 : (3 : ZMod 6037261159)^((6037261159-1)/787) ≠ 1 :=
      @power_ne_one 6037261159 3 ((6037261159-1)/787) [false,true,false,false,false,false,true,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h12413 : (3 : ZMod 6037261159)^((6037261159-1)/12413) ≠ 1 :=
      @power_ne_one 6037261159 3 ((6037261159-1)/12413) [false,true,true,true,true,false,true,true,true,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime103,h103,prime787,h787,prime12413,h12413,True.intro⟩

theorem prime6548374429 : Nat.Prime 6548374429 := by
  apply prime_of_checked 6548374429 2 [2,2,3,545697869] (by decide +kernel)
  · exact @power_one 6548374429 2 (6548374429-1) [false,false,true,true,true,false,false,true,true,true,false,false,false,false,true,false,false,false,false,false,true,false,true,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6548374429)^((6548374429-1)/2) ≠ 1 :=
      @power_ne_one 6548374429 2 ((6548374429-1)/2) [false,true,true,true,false,false,true,true,true,false,false,false,false,true,false,false,false,false,false,true,false,true,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6548374429)^((6548374429-1)/3) ≠ 1 :=
      @power_ne_one 6548374429 2 ((6548374429-1)/3) [false,false,true,false,true,true,false,false,true,false,false,false,false,false,true,true,false,true,false,true,true,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h545697869 : (2 : ZMod 6548374429)^((6548374429-1)/545697869) ≠ 1 :=
      @power_ne_one 6548374429 2 ((6548374429-1)/545697869) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime545697869,h545697869,True.intro⟩

theorem prime7568249459 : Nat.Prime 7568249459 := by
  apply prime_of_checked 7568249459 2 [2,7,11,49144477] (by decide +kernel)
  · exact @power_one 7568249459 2 (7568249459-1) [false,true,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,false,false,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7568249459)^((7568249459-1)/2) ≠ 1 :=
      @power_ne_one 7568249459 2 ((7568249459-1)/2) [true,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,true,false,false,false,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 7568249459)^((7568249459-1)/7) ≠ 1 :=
      @power_ne_one 7568249459 2 ((7568249459-1)/7) [false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,false,true,false,false,false,true,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 7568249459)^((7568249459-1)/11) ≠ 1 :=
      @power_ne_one 7568249459 2 ((7568249459-1)/11) [false,true,true,false,true,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h49144477 : (2 : ZMod 7568249459)^((7568249459-1)/49144477) ≠ 1 :=
      @power_ne_one 7568249459 2 ((7568249459-1)/49144477) [false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime11,h11,prime49144477,h49144477,True.intro⟩

theorem prime10186360211 : Nat.Prime 10186360211 := by
  apply prime_of_checked 10186360211 6 [2,5,13,41,571,3347] (by decide +kernel)
  · exact @power_one 10186360211 6 (10186360211-1) [false,true,false,false,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 10186360211)^((10186360211-1)/2) ≠ 1 :=
      @power_ne_one 10186360211 6 ((10186360211-1)/2) [true,false,false,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 10186360211)^((10186360211-1)/5) ≠ 1 :=
      @power_ne_one 10186360211 6 ((10186360211-1)/5) [false,true,false,true,false,true,true,true,true,false,true,true,false,false,true,false,false,true,true,true,false,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (6 : ZMod 10186360211)^((10186360211-1)/13) ≠ 1 :=
      @power_ne_one 10186360211 6 ((10186360211-1)/13) [false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (6 : ZMod 10186360211)^((10186360211-1)/41) ≠ 1 :=
      @power_ne_one 10186360211 6 ((10186360211-1)/41) [false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h571 : (6 : ZMod 10186360211)^((10186360211-1)/571) ≠ 1 :=
      @power_ne_one 10186360211 6 ((10186360211-1)/571) [false,true,true,false,true,false,false,true,true,false,true,false,true,true,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3347 : (6 : ZMod 10186360211)^((10186360211-1)/3347) ≠ 1 :=
      @power_ne_one 10186360211 6 ((10186360211-1)/3347) [false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime13,h13,prime41,h41,prime571,h571,prime3347,h3347,True.intro⟩

theorem prime10192617091 : Nat.Prime 10192617091 := by
  apply prime_of_checked 10192617091 2 [2,3,3,5,53,2136817] (by decide +kernel)
  · exact @power_one 10192617091 2 (10192617091-1) [false,true,false,false,false,false,false,true,false,true,true,true,true,true,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 10192617091)^((10192617091-1)/2) ≠ 1 :=
      @power_ne_one 10192617091 2 ((10192617091-1)/2) [true,false,false,false,false,false,true,false,true,true,true,true,true,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 10192617091)^((10192617091-1)/3) ≠ 1 :=
      @power_ne_one 10192617091 2 ((10192617091-1)/3) [false,true,true,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 10192617091)^((10192617091-1)/5) ≠ 1 :=
      @power_ne_one 10192617091 2 ((10192617091-1)/5) [false,true,false,true,true,false,false,false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 10192617091)^((10192617091-1)/53) ≠ 1 :=
      @power_ne_one 10192617091 2 ((10192617091-1)/53) [false,true,false,true,true,true,false,true,false,false,false,true,true,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2136817 : (2 : ZMod 10192617091)^((10192617091-1)/2136817) ≠ 1 :=
      @power_ne_one 10192617091 2 ((10192617091-1)/2136817) [false,true,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime53,h53,prime2136817,h2136817,True.intro⟩

theorem prime13105210823 : Nat.Prime 13105210823 := by
  apply prime_of_checked 13105210823 5 [2,11,19,31352179] (by decide +kernel)
  · exact @power_one 13105210823 5 (13105210823-1) [false,true,true,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 13105210823)^((13105210823-1)/2) ≠ 1 :=
      @power_ne_one 13105210823 5 ((13105210823-1)/2) [true,true,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 13105210823)^((13105210823-1)/11) ≠ 1 :=
      @power_ne_one 13105210823 5 ((13105210823-1)/11) [false,true,false,false,true,false,false,false,true,true,true,true,false,false,false,false,true,true,false,false,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 13105210823)^((13105210823-1)/19) ≠ 1 :=
      @power_ne_one 13105210823 5 ((13105210823-1)/19) [false,true,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,true,true,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31352179 : (5 : ZMod 13105210823)^((13105210823-1)/31352179) ≠ 1 :=
      @power_ne_one 13105210823 5 ((13105210823-1)/31352179) [false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime19,h19,prime31352179,h31352179,True.intro⟩

theorem prime15289523429 : Nat.Prime 15289523429 := by
  apply prime_of_checked 15289523429 2 [2,2,179,21354083] (by decide +kernel)
  · exact @power_one 15289523429 2 (15289523429-1) [false,false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 15289523429)^((15289523429-1)/2) ≠ 1 :=
      @power_ne_one 15289523429 2 ((15289523429-1)/2) [false,true,false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h179 : (2 : ZMod 15289523429)^((15289523429-1)/179) ≠ 1 :=
      @power_ne_one 15289523429 2 ((15289523429-1)/179) [false,false,true,true,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21354083 : (2 : ZMod 15289523429)^((15289523429-1)/21354083) ≠ 1 :=
      @power_ne_one 15289523429 2 ((15289523429-1)/21354083) [false,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime179,h179,prime21354083,h21354083,True.intro⟩

theorem prime15289524443 : Nat.Prime 15289524443 := by
  apply prime_of_checked 15289524443 2 [2,149,157,173,1889] (by decide +kernel)
  · exact @power_one 15289524443 2 (15289524443-1) [false,true,false,true,true,false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 15289524443)^((15289524443-1)/2) ≠ 1 :=
      @power_ne_one 15289524443 2 ((15289524443-1)/2) [true,false,true,true,false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h149 : (2 : ZMod 15289524443)^((15289524443-1)/149) ≠ 1 :=
      @power_ne_one 15289524443 2 ((15289524443-1)/149) [false,true,false,false,true,true,true,true,false,false,true,false,false,false,true,true,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h157 : (2 : ZMod 15289524443)^((15289524443-1)/157) ≠ 1 :=
      @power_ne_one 15289524443 2 ((15289524443-1)/157) [false,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,true,false,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h173 : (2 : ZMod 15289524443)^((15289524443-1)/173) ≠ 1 :=
      @power_ne_one 15289524443 2 ((15289524443-1)/173) [false,true,false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1889 : (2 : ZMod 15289524443)^((15289524443-1)/1889) ≠ 1 :=
      @power_ne_one 15289524443 2 ((15289524443-1)/1889) [false,true,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime149,h149,prime157,h157,prime173,h173,prime1889,h1889,True.intro⟩

theorem prime21945032201 : Nat.Prime 21945032201 := by
  apply prime_of_checked 21945032201 12 [2,2,2,5,5,7,7,13,281,613] (by decide +kernel)
  · exact @power_one 21945032201 12 (21945032201-1) [false,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (12 : ZMod 21945032201)^((21945032201-1)/2) ≠ 1 :=
      @power_ne_one 21945032201 12 ((21945032201-1)/2) [false,false,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (12 : ZMod 21945032201)^((21945032201-1)/5) ≠ 1 :=
      @power_ne_one 21945032201 12 ((21945032201-1)/5) [false,false,false,true,false,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (12 : ZMod 21945032201)^((21945032201-1)/7) ≠ 1 :=
      @power_ne_one 21945032201 12 ((21945032201-1)/7) [false,false,false,true,true,true,false,true,true,true,true,true,true,false,true,false,false,false,true,true,true,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (12 : ZMod 21945032201)^((21945032201-1)/13) ≠ 1 :=
      @power_ne_one 21945032201 12 ((21945032201-1)/13) [false,false,false,true,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h281 : (12 : ZMod 21945032201)^((21945032201-1)/281) ≠ 1 :=
      @power_ne_one 21945032201 12 ((21945032201-1)/281) [false,false,false,true,false,false,true,false,true,true,true,false,false,true,false,true,true,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h613 : (12 : ZMod 21945032201)^((21945032201-1)/613) ≠ 1 :=
      @power_ne_one 21945032201 12 ((21945032201-1)/613) [false,false,false,true,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime7,h7,prime7,h7,prime13,h13,prime281,h281,prime613,h613,True.intro⟩

theorem prime24076795627 : Nat.Prime 24076795627 := by
  apply prime_of_checked 24076795627 2 [2,3,3,13,102892289] (by decide +kernel)
  · exact @power_one 24076795627 2 (24076795627-1) [false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,true,false,true,true,false,true,false,false,false,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 24076795627)^((24076795627-1)/2) ≠ 1 :=
      @power_ne_one 24076795627 2 ((24076795627-1)/2) [true,false,true,false,true,true,true,false,true,true,true,true,true,false,true,false,true,true,false,true,false,false,false,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 24076795627)^((24076795627-1)/3) ≠ 1 :=
      @power_ne_one 24076795627 2 ((24076795627-1)/3) [false,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 24076795627)^((24076795627-1)/13) ≠ 1 :=
      @power_ne_one 24076795627 2 ((24076795627-1)/13) [false,true,false,false,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h102892289 : (2 : ZMod 24076795627)^((24076795627-1)/102892289) ≠ 1 :=
      @power_ne_one 24076795627 2 ((24076795627-1)/102892289) [false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime13,h13,prime102892289,h102892289,True.intro⟩

theorem prime24149044637 : Nat.Prime 24149044637 := by
  apply prime_of_checked 24149044637 2 [2,2,6037261159] (by decide +kernel)
  · exact @power_one 24149044637 2 (24149044637-1) [false,false,true,true,true,false,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 24149044637)^((24149044637-1)/2) ≠ 1 :=
      @power_ne_one 24149044637 2 ((24149044637-1)/2) [false,true,true,true,false,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6037261159 : (2 : ZMod 24149044637)^((24149044637-1)/6037261159) ≠ 1 :=
      @power_ne_one 24149044637 2 ((24149044637-1)/6037261159) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime6037261159,h6037261159,True.intro⟩

theorem prime30575023517 : Nat.Prime 30575023517 := by
  apply prime_of_checked 30575023517 2 [2,2,19,19,97,218287] (by decide +kernel)
  · exact @power_one 30575023517 2 (30575023517-1) [false,false,true,true,true,false,false,true,true,false,true,false,true,false,true,true,true,false,false,true,false,true,true,false,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 30575023517)^((30575023517-1)/2) ≠ 1 :=
      @power_ne_one 30575023517 2 ((30575023517-1)/2) [false,true,true,true,false,false,true,true,false,true,false,true,false,true,true,true,false,false,true,false,true,true,false,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 30575023517)^((30575023517-1)/19) ≠ 1 :=
      @power_ne_one 30575023517 2 ((30575023517-1)/19) [false,false,true,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true,false,true,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 30575023517)^((30575023517-1)/97) ≠ 1 :=
      @power_ne_one 30575023517 2 ((30575023517-1)/97) [false,false,true,true,true,false,false,false,true,true,false,true,false,true,false,true,true,false,false,true,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h218287 : (2 : ZMod 30575023517)^((30575023517-1)/218287) ≠ 1 :=
      @power_ne_one 30575023517 2 ((30575023517-1)/218287) [false,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime19,h19,prime19,h19,prime97,h97,prime218287,h218287,True.intro⟩

theorem prime30578909827 : Nat.Prime 30578909827 := by
  apply prime_of_checked 30578909827 3 [2,3,31,251,654991] (by decide +kernel)
  · exact @power_one 30578909827 3 (30578909827-1) [false,true,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 30578909827)^((30578909827-1)/2) ≠ 1 :=
      @power_ne_one 30578909827 3 ((30578909827-1)/2) [true,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 30578909827)^((30578909827-1)/3) ≠ 1 :=
      @power_ne_one 30578909827 3 ((30578909827-1)/3) [false,true,true,false,true,false,true,true,false,false,false,false,false,true,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 30578909827)^((30578909827-1)/31) ≠ 1 :=
      @power_ne_one 30578909827 3 ((30578909827-1)/31) [false,true,true,true,true,true,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h251 : (3 : ZMod 30578909827)^((30578909827-1)/251) ≠ 1 :=
      @power_ne_one 30578909827 3 ((30578909827-1)/251) [false,true,true,false,false,true,true,true,true,true,false,false,true,true,true,true,false,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h654991 : (3 : ZMod 30578909827)^((30578909827-1)/654991) ≠ 1 :=
      @power_ne_one 30578909827 3 ((30578909827-1)/654991) [false,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime31,h31,prime251,h251,prime654991,h654991,True.intro⟩

end A154258.ThreePrime428339
