import Mathlib
import SharpPrime09

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.SharpPrimes

theorem p106787 : Nat.Prime 106787 := by
  apply A154258.KernelPratt.prime_of_checked 106787 2 [2,107,499] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 106787 2 (106787-1) [false,true,false,false,false,true,false,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 106787) ^ ((106787-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 106787 2 ((106787-1)/2) [true,false,false,false,true,false,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 106787) ^ ((106787-1)/107) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 106787 2 ((106787-1)/107) [false,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h499 : (2 : ZMod 106787) ^ ((106787-1)/499) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 106787 2 ((106787-1)/499) [false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p107,h107,p499,h499,True.intro⟩

theorem p119653 : Nat.Prime 119653 := by
  apply A154258.KernelPratt.prime_of_checked 119653 2 [2,2,3,13,13,59] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 119653 2 (119653-1) [false,false,true,false,false,true,true,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 119653) ^ ((119653-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 119653 2 ((119653-1)/2) [false,true,false,false,true,true,false,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 119653) ^ ((119653-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 119653 2 ((119653-1)/3) [false,false,true,true,false,false,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 119653) ^ ((119653-1)/13) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 119653 2 ((119653-1)/13) [false,false,true,false,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 119653) ^ ((119653-1)/59) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 119653 2 ((119653-1)/59) [false,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p13,h13,p13,h13,p59,h59,True.intro⟩

theorem p126359 : Nat.Prime 126359 := by
  apply A154258.KernelPratt.prime_of_checked 126359 7 [2,63179] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 126359 7 (126359-1) [false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 126359) ^ ((126359-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 126359 7 ((126359-1)/2) [true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h63179 : (7 : ZMod 126359) ^ ((126359-1)/63179) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 126359 7 ((126359-1)/63179) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p63179,h63179,True.intro⟩

theorem p133183 : Nat.Prime 133183 := by
  apply A154258.KernelPratt.prime_of_checked 133183 5 [2,3,3,7,7,151] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 133183 5 (133183-1) [false,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 133183) ^ ((133183-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 133183 5 ((133183-1)/2) [true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 133183) ^ ((133183-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 133183 5 ((133183-1)/3) [false,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 133183) ^ ((133183-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 133183 5 ((133183-1)/7) [false,true,false,false,true,false,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h151 : (5 : ZMod 133183) ^ ((133183-1)/151) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 133183 5 ((133183-1)/151) [false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p7,h7,p7,h7,p151,h151,True.intro⟩

theorem p144983 : Nat.Prime 144983 := by
  apply A154258.KernelPratt.prime_of_checked 144983 5 [2,71,1021] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 144983 5 (144983-1) [false,true,true,false,true,false,true,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 144983) ^ ((144983-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 144983 5 ((144983-1)/2) [true,true,false,true,false,true,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (5 : ZMod 144983) ^ ((144983-1)/71) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 144983 5 ((144983-1)/71) [false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1021 : (5 : ZMod 144983) ^ ((144983-1)/1021) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 144983 5 ((144983-1)/1021) [false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p71,h71,p1021,h1021,True.intro⟩

theorem p153277 : Nat.Prime 153277 := by
  apply A154258.KernelPratt.prime_of_checked 153277 2 [2,2,3,53,241] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 153277 2 (153277-1) [false,false,true,true,true,true,false,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 153277) ^ ((153277-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 153277 2 ((153277-1)/2) [false,true,true,true,true,false,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 153277) ^ ((153277-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 153277 2 ((153277-1)/3) [false,false,true,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 153277) ^ ((153277-1)/53) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 153277 2 ((153277-1)/53) [false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (2 : ZMod 153277) ^ ((153277-1)/241) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 153277 2 ((153277-1)/241) [false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p3,h3,p53,h53,p241,h241,True.intro⟩

theorem p163733 : Nat.Prime 163733 := by
  apply A154258.KernelPratt.prime_of_checked 163733 2 [2,2,40933] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 163733 2 (163733-1) [false,false,true,false,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 163733) ^ ((163733-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 163733 2 ((163733-1)/2) [false,true,false,true,false,false,true,true,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h40933 : (2 : ZMod 163733) ^ ((163733-1)/40933) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 163733 2 ((163733-1)/40933) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p40933,h40933,True.intro⟩

theorem p209497 : Nat.Prime 209497 := by
  apply A154258.KernelPratt.prime_of_checked 209497 11 [2,2,2,3,7,29,43] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 209497 11 (209497-1) [false,false,false,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 209497) ^ ((209497-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 209497 11 ((209497-1)/2) [false,false,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 209497) ^ ((209497-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 209497 11 ((209497-1)/3) [false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 209497) ^ ((209497-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 209497 11 ((209497-1)/7) [false,false,false,true,false,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (11 : ZMod 209497) ^ ((209497-1)/29) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 209497 11 ((209497-1)/29) [false,false,false,true,true,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (11 : ZMod 209497) ^ ((209497-1)/43) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 209497 11 ((209497-1)/43) [false,false,false,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p3,h3,p7,h7,p29,h29,p43,h43,True.intro⟩

theorem p234653 : Nat.Prime 234653 := by
  apply A154258.KernelPratt.prime_of_checked 234653 2 [2,2,11,5333] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 234653 2 (234653-1) [false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 234653) ^ ((234653-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 234653 2 ((234653-1)/2) [false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 234653) ^ ((234653-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 234653 2 ((234653-1)/11) [false,false,true,false,true,false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5333 : (2 : ZMod 234653) ^ ((234653-1)/5333) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 234653 2 ((234653-1)/5333) [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p11,h11,p5333,h5333,True.intro⟩

theorem p238747 : Nat.Prime 238747 := by
  apply A154258.KernelPratt.prime_of_checked 238747 3 [2,3,39791] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 238747 3 (238747-1) [false,true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 238747) ^ ((238747-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 238747 3 ((238747-1)/2) [true,false,true,true,false,false,true,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 238747) ^ ((238747-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 238747 3 ((238747-1)/3) [false,true,true,true,true,false,true,true,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h39791 : (3 : ZMod 238747) ^ ((238747-1)/39791) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 238747 3 ((238747-1)/39791) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p39791,h39791,True.intro⟩

theorem p308939 : Nat.Prime 308939 := by
  apply A154258.KernelPratt.prime_of_checked 308939 2 [2,7,22067] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 308939 2 (308939-1) [false,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 308939) ^ ((308939-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 308939 2 ((308939-1)/2) [true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 308939) ^ ((308939-1)/7) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 308939 2 ((308939-1)/7) [false,true,true,false,false,true,true,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h22067 : (2 : ZMod 308939) ^ ((308939-1)/22067) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 308939 2 ((308939-1)/22067) [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p7,h7,p22067,h22067,True.intro⟩

theorem p309769 : Nat.Prime 309769 := by
  apply A154258.KernelPratt.prime_of_checked 309769 13 [2,2,2,3,12907] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 309769 13 (309769-1) [false,false,false,true,false,false,false,false,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 309769) ^ ((309769-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 309769 13 ((309769-1)/2) [false,false,true,false,false,false,false,false,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 309769) ^ ((309769-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 309769 13 ((309769-1)/3) [false,false,false,true,true,false,true,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12907 : (13 : ZMod 309769) ^ ((309769-1)/12907) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 309769 13 ((309769-1)/12907) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p3,h3,p12907,h12907,True.intro⟩

theorem p359767 : Nat.Prime 359767 := by
  apply A154258.KernelPratt.prime_of_checked 359767 6 [2,3,3,11,23,79] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 359767 6 (359767-1) [false,true,true,false,true,false,true,false,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 359767) ^ ((359767-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 359767 6 ((359767-1)/2) [true,true,false,true,false,true,false,true,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 359767) ^ ((359767-1)/3) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 359767 6 ((359767-1)/3) [false,true,false,false,true,true,true,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 359767) ^ ((359767-1)/11) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 359767 6 ((359767-1)/11) [false,true,false,false,false,false,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (6 : ZMod 359767) ^ ((359767-1)/23) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 359767 6 ((359767-1)/23) [false,true,false,true,true,false,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (6 : ZMod 359767) ^ ((359767-1)/79) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 359767 6 ((359767-1)/79) [false,true,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p3,h3,p3,h3,p11,h11,p23,h23,p79,h79,True.intro⟩

theorem p387677 : Nat.Prime 387677 := by
  apply A154258.KernelPratt.prime_of_checked 387677 2 [2,2,19,5101] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 387677 2 (387677-1) [false,false,true,true,true,false,true,false,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 387677) ^ ((387677-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 387677 2 ((387677-1)/2) [false,true,true,true,false,true,false,false,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 387677) ^ ((387677-1)/19) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 387677 2 ((387677-1)/19) [false,false,true,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5101 : (2 : ZMod 387677) ^ ((387677-1)/5101) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 387677 2 ((387677-1)/5101) [false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p19,h19,p5101,h5101,True.intro⟩

theorem p394529 : Nat.Prime 394529 := by
  apply A154258.KernelPratt.prime_of_checked 394529 3 [2,2,2,2,2,12329] (by decide +kernel)
  · exact @A154258.KernelPratt.power_one 394529 3 (394529-1) [false,false,false,false,false,true,false,false,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 394529) ^ ((394529-1)/2) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 394529 3 ((394529-1)/2) [false,false,false,false,true,false,false,true,false,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12329 : (3 : ZMod 394529) ^ ((394529-1)/12329) ≠ 1 :=
      @A154258.KernelPratt.power_ne_one 394529 3 ((394529-1)/12329) [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨p2,h2,p2,h2,p2,h2,p2,h2,p2,h2,p12329,h12329,True.intro⟩

end A154258.SharpPrimes
