import Mathlib
import SharpPrime12

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p19726451 : Nat.Prime 19726451 := by
  apply A154258.KernelPratt.prime_of_checked 19726451 6 [2,5,5,394529] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 19726451 6 (19726451-1) [false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 19726451) ^ ((19726451-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19726451 6 ((19726451-1)/2) [true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 19726451) ^ ((19726451-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19726451 6 ((19726451-1)/5) [false,true,false,true,false,false,true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h394529 : (6 : ZMod 19726451) ^ ((19726451-1)/394529) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 19726451 6 ((19726451-1)/394529) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p5,h5,p394529,h394529,True.intro⟩

theorem p28844513 : Nat.Prime 28844513 := by
  apply A154258.KernelPratt.prime_of_checked 28844513 3 [2,2,2,2,2,17,17,3119] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 28844513 3 (28844513-1) [false,false,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 28844513) ^ ((28844513-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 28844513 3 ((28844513-1)/2) [false,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 28844513) ^ ((28844513-1)/17) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 28844513 3 ((28844513-1)/17) [false,false,false,false,false,true,true,true,true,true,false,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3119 : (3 : ZMod 28844513) ^ ((28844513-1)/3119) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 28844513 3 ((28844513-1)/3119) [false,false,false,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p17,h17,p17,h17,p3119,h3119,True.intro⟩

theorem p45361931 : Nat.Prime 45361931 := by
  apply A154258.KernelPratt.prime_of_checked 45361931 6 [2,5,19,238747] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 45361931 6 (45361931-1) [false,true,false,true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 45361931) ^ ((45361931-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45361931 6 ((45361931-1)/2) [true,false,true,false,false,false,false,true,true,false,true,false,true,false,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 45361931) ^ ((45361931-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45361931 6 ((45361931-1)/5) [false,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (6 : ZMod 45361931) ^ ((45361931-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45361931 6 ((45361931-1)/19) [false,true,true,true,false,false,false,false,false,true,true,true,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h238747 : (6 : ZMod 45361931) ^ ((45361931-1)/238747) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45361931 6 ((45361931-1)/238747) [false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p5,h5,p19,h19,p238747,h238747,True.intro⟩

theorem p45373949 : Nat.Prime 45373949 := by
  apply A154258.KernelPratt.prime_of_checked 45373949 2 [2,2,631,17977] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 45373949 2 (45373949-1) [false,false,true,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 45373949) ^ ((45373949-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45373949 2 ((45373949-1)/2) [false,true,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h631 : (2 : ZMod 45373949) ^ ((45373949-1)/631) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45373949 2 ((45373949-1)/631) [false,false,true,false,false,true,true,true,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17977 : (2 : ZMod 45373949) ^ ((45373949-1)/17977) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 45373949 2 ((45373949-1)/17977) [false,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p631,h631,p17977,h17977,True.intro⟩

theorem p52524767 : Nat.Prime 52524767 := by
  apply A154258.KernelPratt.prime_of_checked 52524767 5 [2,7,7,535967] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 52524767 5 (52524767-1) [false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 52524767) ^ ((52524767-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 52524767 5 ((52524767-1)/2) [true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 52524767) ^ ((52524767-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 52524767 5 ((52524767-1)/7) [false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h535967 : (5 : ZMod 52524767) ^ ((52524767-1)/535967) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 52524767 5 ((52524767-1)/535967) [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p7,h7,p7,h7,p535967,h535967,True.intro⟩

theorem p62926783 : Nat.Prime 62926783 := by
  apply A154258.KernelPratt.prime_of_checked 62926783 5 [2,3,83,126359] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 62926783 5 (62926783-1) [false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 62926783) ^ ((62926783-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 62926783 5 ((62926783-1)/2) [true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 62926783) ^ ((62926783-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 62926783 5 ((62926783-1)/3) [false,true,false,true,false,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (5 : ZMod 62926783) ^ ((62926783-1)/83) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 62926783 5 ((62926783-1)/83) [false,true,false,true,false,false,false,true,true,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h126359 : (5 : ZMod 62926783) ^ ((62926783-1)/126359) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 62926783 5 ((62926783-1)/126359) [false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p83,h83,p126359,h126359,True.intro⟩

theorem p89334341 : Nat.Prime 89334341 := by
  apply A154258.KernelPratt.prime_of_checked 89334341 7 [2,2,5,127,35171] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 89334341 7 (89334341-1) [false,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 89334341) ^ ((89334341-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 89334341 7 ((89334341-1)/2) [false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 89334341) ^ ((89334341-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 89334341 7 ((89334341-1)/5) [false,false,true,false,true,true,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (7 : ZMod 89334341) ^ ((89334341-1)/127) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 89334341 7 ((89334341-1)/127) [false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h35171 : (7 : ZMod 89334341) ^ ((89334341-1)/35171) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 89334341 7 ((89334341-1)/35171) [false,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p5,h5,p127,h127,p35171,h35171,True.intro⟩

theorem p107555491 : Nat.Prime 107555491 := by
  apply A154258.KernelPratt.prime_of_checked 107555491 7 [2,3,3,5,7,7,29,29,29] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 107555491 7 (107555491-1) [false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 107555491) ^ ((107555491-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107555491 7 ((107555491-1)/2) [true,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 107555491) ^ ((107555491-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107555491 7 ((107555491-1)/3) [false,true,true,false,true,true,false,false,false,true,true,true,false,false,false,false,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 107555491) ^ ((107555491-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107555491 7 ((107555491-1)/5) [false,true,false,true,true,true,false,true,true,true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 107555491) ^ ((107555491-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107555491 7 ((107555491-1)/7) [false,true,true,true,false,false,true,true,true,true,false,false,true,true,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (7 : ZMod 107555491) ^ ((107555491-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 107555491 7 ((107555491-1)/29) [false,true,false,true,false,false,false,true,true,true,true,false,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p5,h5,p7,h7,p7,h7,p29,h29,p29,h29,p29,h29,True.intro⟩

theorem p118396877 : Nat.Prime 118396877 := by
  apply A154258.KernelPratt.prime_of_checked 118396877 2 [2,2,13,643,3541] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 118396877 2 (118396877-1) [false,false,true,true,false,false,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 118396877) ^ ((118396877-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 118396877 2 ((118396877-1)/2) [false,true,true,false,false,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 118396877) ^ ((118396877-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 118396877 2 ((118396877-1)/13) [false,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h643 : (2 : ZMod 118396877) ^ ((118396877-1)/643) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 118396877 2 ((118396877-1)/643) [false,false,true,false,false,false,true,false,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3541 : (2 : ZMod 118396877) ^ ((118396877-1)/3541) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 118396877 2 ((118396877-1)/3541) [false,false,true,true,true,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p13,h13,p643,h643,p3541,h3541,True.intro⟩

theorem p203520101 : Nat.Prime 203520101 := by
  apply A154258.KernelPratt.prime_of_checked 203520101 2 [2,2,5,5,7,23,12641] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 203520101 2 (203520101-1) [false,false,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 203520101) ^ ((203520101-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 203520101 2 ((203520101-1)/2) [false,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 203520101) ^ ((203520101-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 203520101 2 ((203520101-1)/5) [false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 203520101) ^ ((203520101-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 203520101 2 ((203520101-1)/7) [false,false,true,true,true,true,true,false,true,true,false,false,false,true,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 203520101) ^ ((203520101-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 203520101 2 ((203520101-1)/23) [false,false,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12641 : (2 : ZMod 203520101) ^ ((203520101-1)/12641) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 203520101 2 ((203520101-1)/12641) [false,false,true,false,false,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p5,h5,p5,h5,p7,h7,p23,h23,p12641,h12641,True.intro⟩

theorem p251343187 : Nat.Prime 251343187 := by
  apply A154258.KernelPratt.prime_of_checked 251343187 2 [2,3,59,710009] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 251343187 2 (251343187-1) [false,true,false,false,true,false,true,false,true,false,false,false,true,true,false,false,true,true,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 251343187) ^ ((251343187-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 251343187 2 ((251343187-1)/2) [true,false,false,true,false,true,false,true,false,false,false,true,true,false,false,true,true,false,true,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 251343187) ^ ((251343187-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 251343187 2 ((251343187-1)/3) [false,true,true,false,false,false,true,true,true,false,true,false,false,true,true,false,false,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 251343187) ^ ((251343187-1)/59) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 251343187 2 ((251343187-1)/59) [false,true,true,false,true,false,true,true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h710009 : (2 : ZMod 251343187) ^ ((251343187-1)/710009) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 251343187 2 ((251343187-1)/710009) [false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p59,h59,p710009,h710009,True.intro⟩

theorem p567451861 : Nat.Prime 567451861 := by
  apply A154258.KernelPratt.prime_of_checked 567451861 2 [2,2,3,5,23,411197] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 567451861 2 (567451861-1) [false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 567451861) ^ ((567451861-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 567451861 2 ((567451861-1)/2) [false,true,false,true,false,true,true,false,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 567451861) ^ ((567451861-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 567451861 2 ((567451861-1)/3) [false,false,true,true,true,false,false,true,true,false,true,false,true,true,false,false,false,true,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 567451861) ^ ((567451861-1)/5) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 567451861 2 ((567451861-1)/5) [false,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 567451861) ^ ((567451861-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 567451861 2 ((567451861-1)/23) [false,false,true,true,false,false,true,false,false,true,true,false,true,true,true,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h411197 : (2 : ZMod 567451861) ^ ((567451861-1)/411197) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 567451861 2 ((567451861-1)/411197) [false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p5,h5,p23,h23,p411197,h411197,True.intro⟩

theorem p710381263 : Nat.Prime 710381263 := by
  apply A154258.KernelPratt.prime_of_checked 710381263 3 [2,3,118396877] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 710381263 3 (710381263-1) [false,true,true,true,false,false,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 710381263) ^ ((710381263-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 710381263 3 ((710381263-1)/2) [true,true,true,false,false,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 710381263) ^ ((710381263-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 710381263 3 ((710381263-1)/3) [false,true,false,true,true,false,false,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h118396877 : (3 : ZMod 710381263) ^ ((710381263-1)/118396877) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 710381263 3 ((710381263-1)/118396877) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p118396877,h118396877,True.intro⟩

theorem p5893435853 : Nat.Prime 5893435853 := by
  apply A154258.KernelPratt.prime_of_checked 5893435853 2 [2,2,73679,19997] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 5893435853 2 (5893435853-1) [false,false,true,true,false,false,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5893435853) ^ ((5893435853-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5893435853 2 ((5893435853-1)/2) [false,true,true,false,false,true,true,true,false,false,false,true,true,false,true,false,true,true,false,false,false,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h73679 : (2 : ZMod 5893435853) ^ ((5893435853-1)/73679) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5893435853 2 ((5893435853-1)/73679) [false,false,true,false,true,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19997 : (2 : ZMod 5893435853) ^ ((5893435853-1)/19997) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 5893435853 2 ((5893435853-1)/19997) [false,false,true,true,true,true,false,false,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p73679,h73679,p19997,h19997,True.intro⟩

theorem p7094236693 : Nat.Prime 7094236693 := by
  apply A154258.KernelPratt.prime_of_checked 7094236693 5 [2,2,3,263,2247857] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 7094236693 5 (7094236693-1) [false,false,true,false,true,false,false,false,false,true,true,false,true,true,true,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 7094236693) ^ ((7094236693-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7094236693 5 ((7094236693-1)/2) [false,true,false,true,false,false,false,false,true,true,false,true,true,true,false,true,false,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 7094236693) ^ ((7094236693-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7094236693 5 ((7094236693-1)/3) [false,false,true,true,true,false,true,false,true,true,true,false,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h263 : (5 : ZMod 7094236693) ^ ((7094236693-1)/263) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7094236693 5 ((7094236693-1)/263) [false,false,true,true,false,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2247857 : (5 : ZMod 7094236693) ^ ((7094236693-1)/2247857) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 7094236693 5 ((7094236693-1)/2247857) [false,false,true,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p263,h263,p2247857,h2247857,True.intro⟩

end A154258.SharpPrimes
