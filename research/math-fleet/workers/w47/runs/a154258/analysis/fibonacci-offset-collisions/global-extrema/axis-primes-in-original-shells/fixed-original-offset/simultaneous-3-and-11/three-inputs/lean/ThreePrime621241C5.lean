import Mathlib
import ThreePrime621241C4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime621241
open A154258.KernelPratt

theorem prime19843 : Nat.Prime 19843 := by
  apply prime_of_checked 19843 19 [2,3,3307] (by decide +kernel)
  · exact @power_one 19843 19 (19843-1) [false,true,false,false,false,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 19843)^((19843-1)/2) ≠ 1 :=
      @power_ne_one 19843 19 ((19843-1)/2) [true,false,false,false,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 19843)^((19843-1)/3) ≠ 1 :=
      @power_ne_one 19843 19 ((19843-1)/3) [false,true,true,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3307 : (19 : ZMod 19843)^((19843-1)/3307) ≠ 1 :=
      @power_ne_one 19843 19 ((19843-1)/3307) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3307,h3307,True.intro⟩

theorem prime19961 : Nat.Prime 19961 := by
  apply prime_of_checked 19961 6 [2,2,2,5,499] (by decide +kernel)
  · exact @power_one 19961 6 (19961-1) [false,false,false,true,true,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 19961)^((19961-1)/2) ≠ 1 :=
      @power_ne_one 19961 6 ((19961-1)/2) [false,false,true,true,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 19961)^((19961-1)/5) ≠ 1 :=
      @power_ne_one 19961 6 ((19961-1)/5) [false,false,false,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h499 : (6 : ZMod 19961)^((19961-1)/499) ≠ 1 :=
      @power_ne_one 19961 6 ((19961-1)/499) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime499,h499,True.intro⟩

theorem prime19997 : Nat.Prime 19997 := by
  apply prime_of_checked 19997 2 [2,2,4999] (by decide +kernel)
  · exact @power_one 19997 2 (19997-1) [false,false,true,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 19997)^((19997-1)/2) ≠ 1 :=
      @power_ne_one 19997 2 ((19997-1)/2) [false,true,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4999 : (2 : ZMod 19997)^((19997-1)/4999) ≠ 1 :=
      @power_ne_one 19997 2 ((19997-1)/4999) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime4999,h4999,True.intro⟩

theorem prime22189 : Nat.Prime 22189 := by
  apply prime_of_checked 22189 2 [2,2,3,43,43] (by decide +kernel)
  · exact @power_one 22189 2 (22189-1) [false,false,true,true,false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 22189)^((22189-1)/2) ≠ 1 :=
      @power_ne_one 22189 2 ((22189-1)/2) [false,true,true,false,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 22189)^((22189-1)/3) ≠ 1 :=
      @power_ne_one 22189 2 ((22189-1)/3) [false,false,true,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 22189)^((22189-1)/43) ≠ 1 :=
      @power_ne_one 22189 2 ((22189-1)/43) [false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime43,h43,prime43,h43,True.intro⟩

theorem prime22811 : Nat.Prime 22811 := by
  apply prime_of_checked 22811 6 [2,5,2281] (by decide +kernel)
  · exact @power_one 22811 6 (22811-1) [false,true,false,true,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 22811)^((22811-1)/2) ≠ 1 :=
      @power_ne_one 22811 6 ((22811-1)/2) [true,false,true,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 22811)^((22811-1)/5) ≠ 1 :=
      @power_ne_one 22811 6 ((22811-1)/5) [false,true,false,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2281 : (6 : ZMod 22811)^((22811-1)/2281) ≠ 1 :=
      @power_ne_one 22811 6 ((22811-1)/2281) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime2281,h2281,True.intro⟩

theorem prime22973 : Nat.Prime 22973 := by
  apply prime_of_checked 22973 2 [2,2,5743] (by decide +kernel)
  · exact @power_one 22973 2 (22973-1) [false,false,true,true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 22973)^((22973-1)/2) ≠ 1 :=
      @power_ne_one 22973 2 ((22973-1)/2) [false,true,true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5743 : (2 : ZMod 22973)^((22973-1)/5743) ≠ 1 :=
      @power_ne_one 22973 2 ((22973-1)/5743) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5743,h5743,True.intro⟩

theorem prime23059 : Nat.Prime 23059 := by
  apply prime_of_checked 23059 3 [2,3,3,3,7,61] (by decide +kernel)
  · exact @power_one 23059 3 (23059-1) [false,true,false,false,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 23059)^((23059-1)/2) ≠ 1 :=
      @power_ne_one 23059 3 ((23059-1)/2) [true,false,false,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 23059)^((23059-1)/3) ≠ 1 :=
      @power_ne_one 23059 3 ((23059-1)/3) [false,true,true,false,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 23059)^((23059-1)/7) ≠ 1 :=
      @power_ne_one 23059 3 ((23059-1)/7) [false,true,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 23059)^((23059-1)/61) ≠ 1 :=
      @power_ne_one 23059 3 ((23059-1)/61) [false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime61,h61,True.intro⟩

theorem prime23333 : Nat.Prime 23333 := by
  apply prime_of_checked 23333 2 [2,2,19,307] (by decide +kernel)
  · exact @power_one 23333 2 (23333-1) [false,false,true,false,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 23333)^((23333-1)/2) ≠ 1 :=
      @power_ne_one 23333 2 ((23333-1)/2) [false,true,false,false,true,false,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 23333)^((23333-1)/19) ≠ 1 :=
      @power_ne_one 23333 2 ((23333-1)/19) [false,false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h307 : (2 : ZMod 23333)^((23333-1)/307) ≠ 1 :=
      @power_ne_one 23333 2 ((23333-1)/307) [false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime19,h19,prime307,h307,True.intro⟩

theorem prime23857 : Nat.Prime 23857 := by
  apply prime_of_checked 23857 5 [2,2,2,2,3,7,71] (by decide +kernel)
  · exact @power_one 23857 5 (23857-1) [false,false,false,false,true,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 23857)^((23857-1)/2) ≠ 1 :=
      @power_ne_one 23857 5 ((23857-1)/2) [false,false,false,true,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 23857)^((23857-1)/3) ≠ 1 :=
      @power_ne_one 23857 5 ((23857-1)/3) [false,false,false,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 23857)^((23857-1)/7) ≠ 1 :=
      @power_ne_one 23857 5 ((23857-1)/7) [false,false,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (5 : ZMod 23857)^((23857-1)/71) ≠ 1 :=
      @power_ne_one 23857 5 ((23857-1)/71) [false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime71,h71,True.intro⟩

theorem prime23899 : Nat.Prime 23899 := by
  apply prime_of_checked 23899 2 [2,3,7,569] (by decide +kernel)
  · exact @power_one 23899 2 (23899-1) [false,true,false,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 23899)^((23899-1)/2) ≠ 1 :=
      @power_ne_one 23899 2 ((23899-1)/2) [true,false,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 23899)^((23899-1)/3) ≠ 1 :=
      @power_ne_one 23899 2 ((23899-1)/3) [false,true,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 23899)^((23899-1)/7) ≠ 1 :=
      @power_ne_one 23899 2 ((23899-1)/7) [false,true,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h569 : (2 : ZMod 23899)^((23899-1)/569) ≠ 1 :=
      @power_ne_one 23899 2 ((23899-1)/569) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime569,h569,True.intro⟩

theorem prime24697 : Nat.Prime 24697 := by
  apply prime_of_checked 24697 5 [2,2,2,3,3,7,7,7] (by decide +kernel)
  · exact @power_one 24697 5 (24697-1) [false,false,false,true,true,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 24697)^((24697-1)/2) ≠ 1 :=
      @power_ne_one 24697 5 ((24697-1)/2) [false,false,true,true,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 24697)^((24697-1)/3) ≠ 1 :=
      @power_ne_one 24697 5 ((24697-1)/3) [false,false,false,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 24697)^((24697-1)/7) ≠ 1 :=
      @power_ne_one 24697 5 ((24697-1)/7) [false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime7,h7,prime7,h7,True.intro⟩

theorem prime25411 : Nat.Prime 25411 := by
  apply prime_of_checked 25411 7 [2,3,5,7,11,11] (by decide +kernel)
  · exact @power_one 25411 7 (25411-1) [false,true,false,false,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 25411)^((25411-1)/2) ≠ 1 :=
      @power_ne_one 25411 7 ((25411-1)/2) [true,false,false,false,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 25411)^((25411-1)/3) ≠ 1 :=
      @power_ne_one 25411 7 ((25411-1)/3) [false,true,true,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 25411)^((25411-1)/5) ≠ 1 :=
      @power_ne_one 25411 7 ((25411-1)/5) [false,true,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 25411)^((25411-1)/7) ≠ 1 :=
      @power_ne_one 25411 7 ((25411-1)/7) [false,true,true,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 25411)^((25411-1)/11) ≠ 1 :=
      @power_ne_one 25411 7 ((25411-1)/11) [false,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime7,h7,prime11,h11,prime11,h11,True.intro⟩

theorem prime25873 : Nat.Prime 25873 := by
  apply prime_of_checked 25873 10 [2,2,2,2,3,7,7,11] (by decide +kernel)
  · exact @power_one 25873 10 (25873-1) [false,false,false,false,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 25873)^((25873-1)/2) ≠ 1 :=
      @power_ne_one 25873 10 ((25873-1)/2) [false,false,false,true,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 25873)^((25873-1)/3) ≠ 1 :=
      @power_ne_one 25873 10 ((25873-1)/3) [false,false,false,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 25873)^((25873-1)/7) ≠ 1 :=
      @power_ne_one 25873 10 ((25873-1)/7) [false,false,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 25873)^((25873-1)/11) ≠ 1 :=
      @power_ne_one 25873 10 ((25873-1)/11) [false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime7,h7,prime11,h11,True.intro⟩

theorem prime26029 : Nat.Prime 26029 := by
  apply prime_of_checked 26029 6 [2,2,3,3,3,241] (by decide +kernel)
  · exact @power_one 26029 6 (26029-1) [false,false,true,true,false,true,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 26029)^((26029-1)/2) ≠ 1 :=
      @power_ne_one 26029 6 ((26029-1)/2) [false,true,true,false,true,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 26029)^((26029-1)/3) ≠ 1 :=
      @power_ne_one 26029 6 ((26029-1)/3) [false,false,true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (6 : ZMod 26029)^((26029-1)/241) ≠ 1 :=
      @power_ne_one 26029 6 ((26029-1)/241) [false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime241,h241,True.intro⟩

theorem prime28069 : Nat.Prime 28069 := by
  apply prime_of_checked 28069 7 [2,2,3,2339] (by decide +kernel)
  · exact @power_one 28069 7 (28069-1) [false,false,true,false,false,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 28069)^((28069-1)/2) ≠ 1 :=
      @power_ne_one 28069 7 ((28069-1)/2) [false,true,false,false,true,false,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 28069)^((28069-1)/3) ≠ 1 :=
      @power_ne_one 28069 7 ((28069-1)/3) [false,false,true,true,false,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2339 : (7 : ZMod 28069)^((28069-1)/2339) ≠ 1 :=
      @power_ne_one 28069 7 ((28069-1)/2339) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime2339,h2339,True.intro⟩

theorem prime28099 : Nat.Prime 28099 := by
  apply prime_of_checked 28099 2 [2,3,3,7,223] (by decide +kernel)
  · exact @power_one 28099 2 (28099-1) [false,true,false,false,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 28099)^((28099-1)/2) ≠ 1 :=
      @power_ne_one 28099 2 ((28099-1)/2) [true,false,false,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 28099)^((28099-1)/3) ≠ 1 :=
      @power_ne_one 28099 2 ((28099-1)/3) [false,true,true,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 28099)^((28099-1)/7) ≠ 1 :=
      @power_ne_one 28099 2 ((28099-1)/7) [false,true,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h223 : (2 : ZMod 28099)^((28099-1)/223) ≠ 1 :=
      @power_ne_one 28099 2 ((28099-1)/223) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime223,h223,True.intro⟩

theorem prime30307 : Nat.Prime 30307 := by
  apply prime_of_checked 30307 2 [2,3,5051] (by decide +kernel)
  · exact @power_one 30307 2 (30307-1) [false,true,false,false,false,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 30307)^((30307-1)/2) ≠ 1 :=
      @power_ne_one 30307 2 ((30307-1)/2) [true,false,false,false,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 30307)^((30307-1)/3) ≠ 1 :=
      @power_ne_one 30307 2 ((30307-1)/3) [false,true,true,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5051 : (2 : ZMod 30307)^((30307-1)/5051) ≠ 1 :=
      @power_ne_one 30307 2 ((30307-1)/5051) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5051,h5051,True.intro⟩

theorem prime30853 : Nat.Prime 30853 := by
  apply prime_of_checked 30853 2 [2,2,3,3,857] (by decide +kernel)
  · exact @power_one 30853 2 (30853-1) [false,false,true,false,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 30853)^((30853-1)/2) ≠ 1 :=
      @power_ne_one 30853 2 ((30853-1)/2) [false,true,false,false,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 30853)^((30853-1)/3) ≠ 1 :=
      @power_ne_one 30853 2 ((30853-1)/3) [false,false,true,true,false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h857 : (2 : ZMod 30853)^((30853-1)/857) ≠ 1 :=
      @power_ne_one 30853 2 ((30853-1)/857) [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime857,h857,True.intro⟩

theorem prime33893 : Nat.Prime 33893 := by
  apply prime_of_checked 33893 2 [2,2,37,229] (by decide +kernel)
  · exact @power_one 33893 2 (33893-1) [false,false,true,false,false,true,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 33893)^((33893-1)/2) ≠ 1 :=
      @power_ne_one 33893 2 ((33893-1)/2) [false,true,false,false,true,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 33893)^((33893-1)/37) ≠ 1 :=
      @power_ne_one 33893 2 ((33893-1)/37) [false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h229 : (2 : ZMod 33893)^((33893-1)/229) ≠ 1 :=
      @power_ne_one 33893 2 ((33893-1)/229) [false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime37,h37,prime229,h229,True.intro⟩

theorem prime34367 : Nat.Prime 34367 := by
  apply prime_of_checked 34367 5 [2,17183] (by decide +kernel)
  · exact @power_one 34367 5 (34367-1) [false,true,true,true,true,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 34367)^((34367-1)/2) ≠ 1 :=
      @power_ne_one 34367 5 ((34367-1)/2) [true,true,true,true,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17183 : (5 : ZMod 34367)^((34367-1)/17183) ≠ 1 :=
      @power_ne_one 34367 5 ((34367-1)/17183) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17183,h17183,True.intro⟩

theorem prime34499 : Nat.Prime 34499 := by
  apply prime_of_checked 34499 2 [2,47,367] (by decide +kernel)
  · exact @power_one 34499 2 (34499-1) [false,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 34499)^((34499-1)/2) ≠ 1 :=
      @power_ne_one 34499 2 ((34499-1)/2) [true,false,false,false,false,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 34499)^((34499-1)/47) ≠ 1 :=
      @power_ne_one 34499 2 ((34499-1)/47) [false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h367 : (2 : ZMod 34499)^((34499-1)/367) ≠ 1 :=
      @power_ne_one 34499 2 ((34499-1)/367) [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime47,h47,prime367,h367,True.intro⟩

theorem prime36637 : Nat.Prime 36637 := by
  apply prime_of_checked 36637 5 [2,2,3,43,71] (by decide +kernel)
  · exact @power_one 36637 5 (36637-1) [false,false,true,true,true,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 36637)^((36637-1)/2) ≠ 1 :=
      @power_ne_one 36637 5 ((36637-1)/2) [false,true,true,true,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 36637)^((36637-1)/3) ≠ 1 :=
      @power_ne_one 36637 5 ((36637-1)/3) [false,false,true,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (5 : ZMod 36637)^((36637-1)/43) ≠ 1 :=
      @power_ne_one 36637 5 ((36637-1)/43) [false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (5 : ZMod 36637)^((36637-1)/71) ≠ 1 :=
      @power_ne_one 36637 5 ((36637-1)/71) [false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime43,h43,prime71,h71,True.intro⟩

theorem prime36721 : Nat.Prime 36721 := by
  apply prime_of_checked 36721 37 [2,2,2,2,3,3,3,5,17] (by decide +kernel)
  · exact @power_one 36721 37 (36721-1) [false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (37 : ZMod 36721)^((36721-1)/2) ≠ 1 :=
      @power_ne_one 36721 37 ((36721-1)/2) [false,false,false,true,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (37 : ZMod 36721)^((36721-1)/3) ≠ 1 :=
      @power_ne_one 36721 37 ((36721-1)/3) [false,false,false,false,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (37 : ZMod 36721)^((36721-1)/5) ≠ 1 :=
      @power_ne_one 36721 37 ((36721-1)/5) [false,false,false,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (37 : ZMod 36721)^((36721-1)/17) ≠ 1 :=
      @power_ne_one 36721 37 ((36721-1)/17) [false,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime5,h5,prime17,h17,True.intro⟩

theorem prime39119 : Nat.Prime 39119 := by
  apply prime_of_checked 39119 11 [2,19559] (by decide +kernel)
  · exact @power_one 39119 11 (39119-1) [false,true,true,true,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 39119)^((39119-1)/2) ≠ 1 :=
      @power_ne_one 39119 11 ((39119-1)/2) [true,true,true,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19559 : (11 : ZMod 39119)^((39119-1)/19559) ≠ 1 :=
      @power_ne_one 39119 11 ((39119-1)/19559) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19559,h19559,True.intro⟩

theorem prime40759 : Nat.Prime 40759 := by
  apply prime_of_checked 40759 3 [2,3,6793] (by decide +kernel)
  · exact @power_one 40759 3 (40759-1) [false,true,true,false,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 40759)^((40759-1)/2) ≠ 1 :=
      @power_ne_one 40759 3 ((40759-1)/2) [true,true,false,true,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 40759)^((40759-1)/3) ≠ 1 :=
      @power_ne_one 40759 3 ((40759-1)/3) [false,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6793 : (3 : ZMod 40759)^((40759-1)/6793) ≠ 1 :=
      @power_ne_one 40759 3 ((40759-1)/6793) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime6793,h6793,True.intro⟩

theorem prime42923 : Nat.Prime 42923 := by
  apply prime_of_checked 42923 2 [2,11,1951] (by decide +kernel)
  · exact @power_one 42923 2 (42923-1) [false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 42923)^((42923-1)/2) ≠ 1 :=
      @power_ne_one 42923 2 ((42923-1)/2) [true,false,true,false,true,false,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 42923)^((42923-1)/11) ≠ 1 :=
      @power_ne_one 42923 2 ((42923-1)/11) [false,true,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1951 : (2 : ZMod 42923)^((42923-1)/1951) ≠ 1 :=
      @power_ne_one 42923 2 ((42923-1)/1951) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime1951,h1951,True.intro⟩

theorem prime46591 : Nat.Prime 46591 := by
  apply prime_of_checked 46591 6 [2,3,5,1553] (by decide +kernel)
  · exact @power_one 46591 6 (46591-1) [false,true,true,true,true,true,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 46591)^((46591-1)/2) ≠ 1 :=
      @power_ne_one 46591 6 ((46591-1)/2) [true,true,true,true,true,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 46591)^((46591-1)/3) ≠ 1 :=
      @power_ne_one 46591 6 ((46591-1)/3) [false,true,false,true,false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 46591)^((46591-1)/5) ≠ 1 :=
      @power_ne_one 46591 6 ((46591-1)/5) [false,true,true,false,false,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1553 : (6 : ZMod 46591)^((46591-1)/1553) ≠ 1 :=
      @power_ne_one 46591 6 ((46591-1)/1553) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime1553,h1553,True.intro⟩

theorem prime48761 : Nat.Prime 48761 := by
  apply prime_of_checked 48761 3 [2,2,2,5,23,53] (by decide +kernel)
  · exact @power_one 48761 3 (48761-1) [false,false,false,true,true,true,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 48761)^((48761-1)/2) ≠ 1 :=
      @power_ne_one 48761 3 ((48761-1)/2) [false,false,true,true,true,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 48761)^((48761-1)/5) ≠ 1 :=
      @power_ne_one 48761 3 ((48761-1)/5) [false,false,false,true,true,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 48761)^((48761-1)/23) ≠ 1 :=
      @power_ne_one 48761 3 ((48761-1)/23) [false,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 48761)^((48761-1)/53) ≠ 1 :=
      @power_ne_one 48761 3 ((48761-1)/53) [false,false,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime23,h23,prime53,h53,True.intro⟩

theorem prime50111 : Nat.Prime 50111 := by
  apply prime_of_checked 50111 17 [2,5,5011] (by decide +kernel)
  · exact @power_one 50111 17 (50111-1) [false,true,true,true,true,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 50111)^((50111-1)/2) ≠ 1 :=
      @power_ne_one 50111 17 ((50111-1)/2) [true,true,true,true,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 50111)^((50111-1)/5) ≠ 1 :=
      @power_ne_one 50111 17 ((50111-1)/5) [false,true,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5011 : (17 : ZMod 50111)^((50111-1)/5011) ≠ 1 :=
      @power_ne_one 50111 17 ((50111-1)/5011) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5011,h5011,True.intro⟩

theorem prime54437 : Nat.Prime 54437 := by
  apply prime_of_checked 54437 2 [2,2,31,439] (by decide +kernel)
  · exact @power_one 54437 2 (54437-1) [false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 54437)^((54437-1)/2) ≠ 1 :=
      @power_ne_one 54437 2 ((54437-1)/2) [false,true,false,false,true,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 54437)^((54437-1)/31) ≠ 1 :=
      @power_ne_one 54437 2 ((54437-1)/31) [false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h439 : (2 : ZMod 54437)^((54437-1)/439) ≠ 1 :=
      @power_ne_one 54437 2 ((54437-1)/439) [false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime31,h31,prime439,h439,True.intro⟩

theorem prime54647 : Nat.Prime 54647 := by
  apply prime_of_checked 54647 5 [2,89,307] (by decide +kernel)
  · exact @power_one 54647 5 (54647-1) [false,true,true,false,true,true,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 54647)^((54647-1)/2) ≠ 1 :=
      @power_ne_one 54647 5 ((54647-1)/2) [true,true,false,true,true,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (5 : ZMod 54647)^((54647-1)/89) ≠ 1 :=
      @power_ne_one 54647 5 ((54647-1)/89) [false,true,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h307 : (5 : ZMod 54647)^((54647-1)/307) ≠ 1 :=
      @power_ne_one 54647 5 ((54647-1)/307) [false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime89,h89,prime307,h307,True.intro⟩

theorem prime55829 : Nat.Prime 55829 := by
  apply prime_of_checked 55829 2 [2,2,17,821] (by decide +kernel)
  · exact @power_one 55829 2 (55829-1) [false,false,true,false,true,false,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 55829)^((55829-1)/2) ≠ 1 :=
      @power_ne_one 55829 2 ((55829-1)/2) [false,true,false,true,false,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 55829)^((55829-1)/17) ≠ 1 :=
      @power_ne_one 55829 2 ((55829-1)/17) [false,false,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h821 : (2 : ZMod 55829)^((55829-1)/821) ≠ 1 :=
      @power_ne_one 55829 2 ((55829-1)/821) [false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime17,h17,prime821,h821,True.intro⟩

theorem prime56773 : Nat.Prime 56773 := by
  apply prime_of_checked 56773 2 [2,2,3,3,19,83] (by decide +kernel)
  · exact @power_one 56773 2 (56773-1) [false,false,true,false,false,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 56773)^((56773-1)/2) ≠ 1 :=
      @power_ne_one 56773 2 ((56773-1)/2) [false,true,false,false,false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 56773)^((56773-1)/3) ≠ 1 :=
      @power_ne_one 56773 2 ((56773-1)/3) [false,false,true,true,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 56773)^((56773-1)/19) ≠ 1 :=
      @power_ne_one 56773 2 ((56773-1)/19) [false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h83 : (2 : ZMod 56773)^((56773-1)/83) ≠ 1 :=
      @power_ne_one 56773 2 ((56773-1)/83) [false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime19,h19,prime83,h83,True.intro⟩

theorem prime60601 : Nat.Prime 60601 := by
  apply prime_of_checked 60601 11 [2,2,2,3,5,5,101] (by decide +kernel)
  · exact @power_one 60601 11 (60601-1) [false,false,false,true,true,true,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 60601)^((60601-1)/2) ≠ 1 :=
      @power_ne_one 60601 11 ((60601-1)/2) [false,false,true,true,true,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 60601)^((60601-1)/3) ≠ 1 :=
      @power_ne_one 60601 11 ((60601-1)/3) [false,false,false,true,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 60601)^((60601-1)/5) ≠ 1 :=
      @power_ne_one 60601 11 ((60601-1)/5) [false,false,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (11 : ZMod 60601)^((60601-1)/101) ≠ 1 :=
      @power_ne_one 60601 11 ((60601-1)/101) [false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime101,h101,True.intro⟩

theorem prime61027 : Nat.Prime 61027 := by
  apply prime_of_checked 61027 2 [2,3,7,1453] (by decide +kernel)
  · exact @power_one 61027 2 (61027-1) [false,true,false,false,false,true,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 61027)^((61027-1)/2) ≠ 1 :=
      @power_ne_one 61027 2 ((61027-1)/2) [true,false,false,false,true,true,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 61027)^((61027-1)/3) ≠ 1 :=
      @power_ne_one 61027 2 ((61027-1)/3) [false,true,true,false,true,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 61027)^((61027-1)/7) ≠ 1 :=
      @power_ne_one 61027 2 ((61027-1)/7) [false,true,true,true,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1453 : (2 : ZMod 61027)^((61027-1)/1453) ≠ 1 :=
      @power_ne_one 61027 2 ((61027-1)/1453) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime1453,h1453,True.intro⟩

theorem prime61151 : Nat.Prime 61151 := by
  apply prime_of_checked 61151 31 [2,5,5,1223] (by decide +kernel)
  · exact @power_one 61151 31 (61151-1) [false,true,true,true,true,false,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (31 : ZMod 61151)^((61151-1)/2) ≠ 1 :=
      @power_ne_one 61151 31 ((61151-1)/2) [true,true,true,true,false,true,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (31 : ZMod 61151)^((61151-1)/5) ≠ 1 :=
      @power_ne_one 61151 31 ((61151-1)/5) [false,true,true,false,false,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1223 : (31 : ZMod 61151)^((61151-1)/1223) ≠ 1 :=
      @power_ne_one 61151 31 ((61151-1)/1223) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime1223,h1223,True.intro⟩

theorem prime62141 : Nat.Prime 62141 := by
  apply prime_of_checked 62141 2 [2,2,5,13,239] (by decide +kernel)
  · exact @power_one 62141 2 (62141-1) [false,false,true,true,true,true,false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 62141)^((62141-1)/2) ≠ 1 :=
      @power_ne_one 62141 2 ((62141-1)/2) [false,true,true,true,true,false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 62141)^((62141-1)/5) ≠ 1 :=
      @power_ne_one 62141 2 ((62141-1)/5) [false,false,true,true,false,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 62141)^((62141-1)/13) ≠ 1 :=
      @power_ne_one 62141 2 ((62141-1)/13) [false,false,true,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h239 : (2 : ZMod 62141)^((62141-1)/239) ≠ 1 :=
      @power_ne_one 62141 2 ((62141-1)/239) [false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime13,h13,prime239,h239,True.intro⟩

theorem prime62723 : Nat.Prime 62723 := by
  apply prime_of_checked 62723 2 [2,11,2851] (by decide +kernel)
  · exact @power_one 62723 2 (62723-1) [false,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 62723)^((62723-1)/2) ≠ 1 :=
      @power_ne_one 62723 2 ((62723-1)/2) [true,false,false,false,false,false,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 62723)^((62723-1)/11) ≠ 1 :=
      @power_ne_one 62723 2 ((62723-1)/11) [false,true,true,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2851 : (2 : ZMod 62723)^((62723-1)/2851) ≠ 1 :=
      @power_ne_one 62723 2 ((62723-1)/2851) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime2851,h2851,True.intro⟩

theorem prime64871 : Nat.Prime 64871 := by
  apply prime_of_checked 64871 7 [2,5,13,499] (by decide +kernel)
  · exact @power_one 64871 7 (64871-1) [false,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 64871)^((64871-1)/2) ≠ 1 :=
      @power_ne_one 64871 7 ((64871-1)/2) [true,true,false,false,true,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 64871)^((64871-1)/5) ≠ 1 :=
      @power_ne_one 64871 7 ((64871-1)/5) [false,true,true,true,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 64871)^((64871-1)/13) ≠ 1 :=
      @power_ne_one 64871 7 ((64871-1)/13) [false,true,true,true,true,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h499 : (7 : ZMod 64871)^((64871-1)/499) ≠ 1 :=
      @power_ne_one 64871 7 ((64871-1)/499) [false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime13,h13,prime499,h499,True.intro⟩

theorem prime66467 : Nat.Prime 66467 := by
  apply prime_of_checked 66467 2 [2,167,199] (by decide +kernel)
  · exact @power_one 66467 2 (66467-1) [false,true,false,false,false,true,false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 66467)^((66467-1)/2) ≠ 1 :=
      @power_ne_one 66467 2 ((66467-1)/2) [true,false,false,false,true,false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h167 : (2 : ZMod 66467)^((66467-1)/167) ≠ 1 :=
      @power_ne_one 66467 2 ((66467-1)/167) [false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h199 : (2 : ZMod 66467)^((66467-1)/199) ≠ 1 :=
      @power_ne_one 66467 2 ((66467-1)/199) [false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime167,h167,prime199,h199,True.intro⟩

end A154258.ThreePrime621241
