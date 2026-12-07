import PrimeIndex
import PrefixBlock00
import PrefixBlock01
import PrefixBlock02
import PrefixBlock03
import PrefixBlock04
import PrefixBlock05
import PrefixBlock06
import PrefixBlock07
import PrefixBlock08
import PrefixBlock09
import PrefixBlock10
import PrefixBlock11
import PrefixBlock12
import PrefixBlock13
import PrefixBlock14
import PrefixBlock15
import PrefixBlock16
import PrefixBlock17
import PrefixBlock18
import PrefixBlock19
import PrefixBlock20
import PrefixBlock21
import PrefixBlock22
import PrefixBlock23
import PrefixBlock24
import PrefixBlock25
import PrefixBlock26
import PrefixBlock27
import PrefixBlock28
import PrefixBlock29
import PrefixBlock30
import PrefixBlock31
import PrefixBlock32
import PrefixBlock33
import PrefixBlock34
import PrefixBlock35
import PrefixBlock36
import PrefixBlock37
import PrefixBlock38
import PrefixBlock39
import PrefixBlock40
import PrefixBlock41
import PrefixBlock42
import PrefixBlock43
import PrefixBlock44
import PrefixBlock45
import PrefixBlock46
import PrefixBlock47
import PrefixBlock48
namespace A257926Finite.Subset200000
open OMA.S_oeis_a257926
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem b0 : Nat.count Nat.Prime 0 = 0 := rfl
private theorem b1 : Nat.count Nat.Prime 4096 = 564 := PrefixBlock00.checked b0 4096 (by decide)
private theorem b2 : Nat.count Nat.Prime 8192 = 1028 := PrefixBlock01.checked b1 4096 (by decide)
private theorem b3 : Nat.count Nat.Prime 12288 = 1469 := PrefixBlock02.checked b2 4096 (by decide)
private theorem b4 : Nat.count Nat.Prime 16384 = 1900 := PrefixBlock03.checked b3 4096 (by decide)
private theorem b5 : Nat.count Nat.Prime 20480 = 2312 := PrefixBlock04.checked b4 4096 (by decide)
private theorem b6 : Nat.count Nat.Prime 24576 = 2725 := PrefixBlock05.checked b5 4096 (by decide)
private theorem b7 : Nat.count Nat.Prime 28672 = 3124 := PrefixBlock06.checked b6 4096 (by decide)
private theorem b8 : Nat.count Nat.Prime 32768 = 3512 := PrefixBlock07.checked b7 4096 (by decide)
private theorem b9 : Nat.count Nat.Prime 36864 = 3908 := PrefixBlock08.checked b8 4096 (by decide)
private theorem b10 : Nat.count Nat.Prime 40960 = 4288 := PrefixBlock09.checked b9 4096 (by decide)
private theorem b11 : Nat.count Nat.Prime 45056 = 4678 := PrefixBlock10.checked b10 4096 (by decide)
private theorem b12 : Nat.count Nat.Prime 49152 = 5051 := PrefixBlock11.checked b11 4096 (by decide)
private theorem b13 : Nat.count Nat.Prime 53248 = 5432 := PrefixBlock12.checked b12 4096 (by decide)
private theorem b14 : Nat.count Nat.Prime 57344 = 5814 := PrefixBlock13.checked b13 4096 (by decide)
private theorem b15 : Nat.count Nat.Prime 61440 = 6179 := PrefixBlock14.checked b14 4096 (by decide)
private theorem b16 : Nat.count Nat.Prime 65536 = 6542 := PrefixBlock15.checked b15 4096 (by decide)
private theorem b17 : Nat.count Nat.Prime 69632 = 6906 := PrefixBlock16.checked b16 4096 (by decide)
private theorem b18 : Nat.count Nat.Prime 73728 = 7281 := PrefixBlock17.checked b17 4096 (by decide)
private theorem b19 : Nat.count Nat.Prime 77824 = 7649 := PrefixBlock18.checked b18 4096 (by decide)
private theorem b20 : Nat.count Nat.Prime 81920 = 8009 := PrefixBlock19.checked b19 4096 (by decide)
private theorem b21 : Nat.count Nat.Prime 86016 = 8363 := PrefixBlock20.checked b20 4096 (by decide)
private theorem b22 : Nat.count Nat.Prime 90112 = 8727 := PrefixBlock21.checked b21 4096 (by decide)
private theorem b23 : Nat.count Nat.Prime 94208 = 9087 := PrefixBlock22.checked b22 4096 (by decide)
private theorem b24 : Nat.count Nat.Prime 98304 = 9439 := PrefixBlock23.checked b23 4096 (by decide)
private theorem b25 : Nat.count Nat.Prime 102400 = 9805 := PrefixBlock24.checked b24 4096 (by decide)
private theorem b26 : Nat.count Nat.Prime 106496 = 10151 := PrefixBlock25.checked b25 4096 (by decide)
private theorem b27 : Nat.count Nat.Prime 110592 = 10499 := PrefixBlock26.checked b26 4096 (by decide)
private theorem b28 : Nat.count Nat.Prime 114688 = 10846 := PrefixBlock27.checked b27 4096 (by decide)
private theorem b29 : Nat.count Nat.Prime 118784 = 11196 := PrefixBlock28.checked b28 4096 (by decide)
private theorem b30 : Nat.count Nat.Prime 122880 = 11554 := PrefixBlock29.checked b29 4096 (by decide)
private theorem b31 : Nat.count Nat.Prime 126976 = 11900 := PrefixBlock30.checked b30 4096 (by decide)
private theorem b32 : Nat.count Nat.Prime 131072 = 12251 := PrefixBlock31.checked b31 4096 (by decide)
private theorem b33 : Nat.count Nat.Prime 135168 = 12589 := PrefixBlock32.checked b32 4096 (by decide)
private theorem b34 : Nat.count Nat.Prime 139264 = 12941 := PrefixBlock33.checked b33 4096 (by decide)
private theorem b35 : Nat.count Nat.Prime 143360 = 13289 := PrefixBlock34.checked b34 4096 (by decide)
private theorem b36 : Nat.count Nat.Prime 147456 = 13631 := PrefixBlock35.checked b35 4096 (by decide)
private theorem b37 : Nat.count Nat.Prime 151552 = 13982 := PrefixBlock36.checked b36 4096 (by decide)
private theorem b38 : Nat.count Nat.Prime 155648 = 14327 := PrefixBlock37.checked b37 4096 (by decide)
private theorem b39 : Nat.count Nat.Prime 159744 = 14662 := PrefixBlock38.checked b38 4096 (by decide)
private theorem b40 : Nat.count Nat.Prime 163840 = 14999 := PrefixBlock39.checked b39 4096 (by decide)
private theorem b41 : Nat.count Nat.Prime 167936 = 15334 := PrefixBlock40.checked b40 4096 (by decide)
private theorem b42 : Nat.count Nat.Prime 172032 = 15670 := PrefixBlock41.checked b41 4096 (by decide)
private theorem b43 : Nat.count Nat.Prime 176128 = 16003 := PrefixBlock42.checked b42 4096 (by decide)
private theorem b44 : Nat.count Nat.Prime 180224 = 16357 := PrefixBlock43.checked b43 4096 (by decide)
private theorem b45 : Nat.count Nat.Prime 184320 = 16690 := PrefixBlock44.checked b44 4096 (by decide)
private theorem b46 : Nat.count Nat.Prime 188416 = 17032 := PrefixBlock45.checked b45 4096 (by decide)
private theorem b47 : Nat.count Nat.Prime 192512 = 17369 := PrefixBlock46.checked b46 4096 (by decide)
private theorem b48 : Nat.count Nat.Prime 196608 = 17704 := PrefixBlock47.checked b47 4096 (by decide)
private theorem p3 : prime 2 = 3 := by
  apply prime_at_of_count (index := 2) (p := 3) (by norm_num1)
  have h : PrefixBlock00.value 3 = 2-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 3 (by decide)).trans h
private theorem p5 : prime 3 = 5 := by
  apply prime_at_of_count (index := 3) (p := 5) (by norm_num1)
  have h : PrefixBlock00.value 5 = 3-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 5 (by decide)).trans h
private theorem p7 : prime 4 = 7 := by
  apply prime_at_of_count (index := 4) (p := 7) (by norm_num1)
  have h : PrefixBlock00.value 7 = 4-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 7 (by decide)).trans h
private theorem p13 : prime 6 = 13 := by
  apply prime_at_of_count (index := 6) (p := 13) (by norm_num1)
  have h : PrefixBlock00.value 13 = 6-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 13 (by decide)).trans h
private theorem p19 : prime 8 = 19 := by
  apply prime_at_of_count (index := 8) (p := 19) (by norm_num1)
  have h : PrefixBlock00.value 19 = 8-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 19 (by decide)).trans h
private theorem p23 : prime 9 = 23 := by
  apply prime_at_of_count (index := 9) (p := 23) (by norm_num1)
  have h : PrefixBlock00.value 23 = 9-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 23 (by decide)).trans h
private theorem p31 : prime 11 = 31 := by
  apply prime_at_of_count (index := 11) (p := 31) (by norm_num1)
  have h : PrefixBlock00.value 31 = 11-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 31 (by decide)).trans h
private theorem p37 : prime 12 = 37 := by
  apply prime_at_of_count (index := 12) (p := 37) (by norm_num1)
  have h : PrefixBlock00.value 37 = 12-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 37 (by decide)).trans h
private theorem p71 : prime 20 = 71 := by
  apply prime_at_of_count (index := 20) (p := 71) (by norm_num1)
  have h : PrefixBlock00.value 71 = 20-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 71 (by decide)).trans h
private theorem p79 : prime 22 = 79 := by
  apply prime_at_of_count (index := 22) (p := 79) (by norm_num1)
  have h : PrefixBlock00.value 79 = 22-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 79 (by decide)).trans h
private theorem p89 : prime 24 = 89 := by
  apply prime_at_of_count (index := 24) (p := 89) (by norm_num1)
  have h : PrefixBlock00.value 89 = 24-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 89 (by decide)).trans h
private theorem p107 : prime 28 = 107 := by
  apply prime_at_of_count (index := 28) (p := 107) (by norm_num1)
  have h : PrefixBlock00.value 107 = 28-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 107 (by decide)).trans h
private theorem p113 : prime 30 = 113 := by
  apply prime_at_of_count (index := 30) (p := 113) (by norm_num1)
  have h : PrefixBlock00.value 113 = 30-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 113 (by decide)).trans h
private theorem p131 : prime 32 = 131 := by
  apply prime_at_of_count (index := 32) (p := 131) (by norm_num1)
  have h : PrefixBlock00.value 131 = 32-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 131 (by decide)).trans h
private theorem p173 : prime 40 = 173 := by
  apply prime_at_of_count (index := 40) (p := 173) (by norm_num1)
  have h : PrefixBlock00.value 173 = 40-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 173 (by decide)).trans h
private theorem p281 : prime 60 = 281 := by
  apply prime_at_of_count (index := 60) (p := 281) (by norm_num1)
  have h : PrefixBlock00.value 281 = 60-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 281 (by decide)).trans h
private theorem p389 : prime 77 = 389 := by
  apply prime_at_of_count (index := 77) (p := 389) (by norm_num1)
  have h : PrefixBlock00.value 389 = 77-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 389 (by decide)).trans h
private theorem p619 : prime 114 = 619 := by
  apply prime_at_of_count (index := 114) (p := 619) (by norm_num1)
  have h : PrefixBlock00.value 619 = 114-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 619 (by decide)).trans h
private theorem p1283 : prime 208 = 1283 := by
  apply prime_at_of_count (index := 208) (p := 1283) (by norm_num1)
  have h : PrefixBlock00.value 1283 = 208-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 1283 (by decide)).trans h
private theorem p2347 : prime 348 = 2347 := by
  apply prime_at_of_count (index := 348) (p := 2347) (by norm_num1)
  have h : PrefixBlock00.value 2347 = 348-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 2347 (by decide)).trans h
private theorem p2447 : prime 363 = 2447 := by
  apply prime_at_of_count (index := 363) (p := 2447) (by norm_num1)
  have h : PrefixBlock00.value 2447 = 363-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 2447 (by decide)).trans h
private theorem p5987 : prime 783 = 5987 := by
  apply prime_at_of_count (index := 783) (p := 5987) (by norm_num1)
  have h : PrefixBlock01.value 1891 = 783-1 := by decide +kernel
  exact (PrefixBlock01.checked b1 1891 (by decide)).trans h
private theorem p11657 : prime 1400 = 11657 := by
  apply prime_at_of_count (index := 1400) (p := 11657) (by norm_num1)
  have h : PrefixBlock02.value 3465 = 1400-1 := by decide +kernel
  exact (PrefixBlock02.checked b2 3465 (by decide)).trans h
private theorem p19949 : prime 2255 = 19949 := by
  apply prime_at_of_count (index := 2255) (p := 19949) (by norm_num1)
  have h : PrefixBlock04.value 3565 = 2255-1 := by decide +kernel
  exact (PrefixBlock04.checked b4 3565 (by decide)).trans h
private theorem p22901 : prime 2556 = 22901 := by
  apply prime_at_of_count (index := 2556) (p := 22901) (by norm_num1)
  have h : PrefixBlock05.value 2421 = 2556-1 := by decide +kernel
  exact (PrefixBlock05.checked b5 2421 (by decide)).trans h
private theorem p41621 : prime 4354 = 41621 := by
  apply prime_at_of_count (index := 4354) (p := 41621) (by norm_num1)
  have h : PrefixBlock10.value 661 = 4354-1 := by decide +kernel
  exact (PrefixBlock10.checked b10 661 (by decide)).trans h
private theorem p48611 : prime 5000 = 48611 := by
  apply prime_at_of_count (index := 5000) (p := 48611) (by norm_num1)
  have h : PrefixBlock11.value 3555 = 5000-1 := by decide +kernel
  exact (PrefixBlock11.checked b11 3555 (by decide)).trans h
private theorem p86837 : prime 8436 = 86837 := by
  apply prime_at_of_count (index := 8436) (p := 86837) (by norm_num1)
  have h : PrefixBlock21.value 821 = 8436-1 := by decide +kernel
  exact (PrefixBlock21.checked b21 821 (by decide)).trans h
private theorem p137699 : prime 12816 = 137699 := by
  apply prime_at_of_count (index := 12816) (p := 137699) (by norm_num1)
  have h : PrefixBlock33.value 2531 = 12816-1 := by decide +kernel
  exact (PrefixBlock33.checked b33 2531 (by decide)).trans h
private theorem p168071 : prime 15344 = 168071 := by
  apply prime_at_of_count (index := 15344) (p := 168071) (by norm_num1)
  have h : PrefixBlock41.value 135 = 15344-1 := by decide +kernel
  exact (PrefixBlock41.checked b41 135 (by decide)).trans h
def Holds (n : ℕ) := ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*n)+2 = prime (i*n)*prime (j*n)
private theorem case1 : Holds 1 := by
  refine ⟨6,2,3,by decide,by decide,by decide,?_⟩
  change prime 6+2 = prime 2*prime 3
  exact (congrArg (fun z : ℕ => z+2) p13).trans ((by decide : 13+2 = 3*5).trans (congrArg₂ Nat.mul p3 p5).symm)
private theorem case2 : Holds 2 := by
  refine ⟨4,1,2,by decide,by decide,by decide,?_⟩
  change prime 8+2 = prime 2*prime 4
  exact (congrArg (fun z : ℕ => z+2) p19).trans ((by decide : 19+2 = 3*7).trans (congrArg₂ Nat.mul p3 p7).symm)
private theorem case3 : Holds 3 := by
  refine ⟨10,1,3,by decide,by decide,by decide,?_⟩
  change prime 30+2 = prime 3*prime 9
  exact (congrArg (fun z : ℕ => z+2) p113).trans ((by decide : 113+2 = 5*23).trans (congrArg₂ Nat.mul p5 p23).symm)
private theorem case4 : Holds 4 := by
  refine ⟨8,1,2,by decide,by decide,by decide,?_⟩
  change prime 32+2 = prime 4*prime 8
  exact (congrArg (fun z : ℕ => z+2) p131).trans ((by decide : 131+2 = 7*19).trans (congrArg₂ Nat.mul p7 p19).symm)
private theorem case5 : Holds 5 := by
  refine ⟨451,4,12,by decide,by decide,by decide,?_⟩
  change prime 2255+2 = prime 20*prime 60
  exact (congrArg (fun z : ℕ => z+2) p19949).trans ((by decide : 19949+2 = 71*281).trans (congrArg₂ Nat.mul p71 p281).symm)
private theorem case6 : Holds 6 := by
  refine ⟨426,2,19,by decide,by decide,by decide,?_⟩
  change prime 2556+2 = prime 12*prime 114
  exact (congrArg (fun z : ℕ => z+2) p22901).trans ((by decide : 22901+2 = 37*619).trans (congrArg₂ Nat.mul p37 p619).symm)
private theorem case7 : Holds 7 := by
  refine ⟨622,4,11,by decide,by decide,by decide,?_⟩
  change prime 4354+2 = prime 28*prime 77
  exact (congrArg (fun z : ℕ => z+2) p41621).trans ((by decide : 41621+2 = 107*389).trans (congrArg₂ Nat.mul p107 p389).symm)
private theorem case8 : Holds 8 := by
  refine ⟨175,3,4,by decide,by decide,by decide,?_⟩
  change prime 1400+2 = prime 24*prime 32
  exact (congrArg (fun z : ℕ => z+2) p11657).trans ((by decide : 11657+2 = 89*131).trans (congrArg₂ Nat.mul p89 p131).symm)
private theorem case9 : Holds 9 := by
  refine ⟨1424,1,87,by decide,by decide,by decide,?_⟩
  change prime 12816+2 = prime 9*prime 783
  exact (congrArg (fun z : ℕ => z+2) p137699).trans ((by decide : 137699+2 = 23*5987).trans (congrArg₂ Nat.mul p23 p5987).symm)
private theorem case10 : Holds 10 := by
  refine ⟨500,4,6,by decide,by decide,by decide,?_⟩
  change prime 5000+2 = prime 40*prime 60
  exact (congrArg (fun z : ℕ => z+2) p48611).trans ((by decide : 48611+2 = 173*281).trans (congrArg₂ Nat.mul p173 p281).symm)
private theorem case11 : Holds 11 := by
  refine ⟨33,1,2,by decide,by decide,by decide,?_⟩
  change prime 363+2 = prime 11*prime 22
  exact (congrArg (fun z : ℕ => z+2) p2447).trans ((by decide : 2447+2 = 31*79).trans (congrArg₂ Nat.mul p31 p79).symm)
private theorem case12 : Holds 12 := by
  refine ⟨703,1,29,by decide,by decide,by decide,?_⟩
  change prime 8436+2 = prime 12*prime 348
  exact (congrArg (fun z : ℕ => z+2) p86837).trans ((by decide : 86837+2 = 37*2347).trans (congrArg₂ Nat.mul p37 p2347).symm)
private theorem case16 : Holds 16 := by
  refine ⟨959,2,13,by decide,by decide,by decide,?_⟩
  change prime 15344+2 = prime 32*prime 208
  exact (congrArg (fun z : ℕ => z+2) p168071).trans ((by decide : 168071+2 = 131*1283).trans (congrArg₂ Nat.mul p131 p1283).symm)
private theorem case20 : Holds 20 := by
  refine ⟨250,2,3,by decide,by decide,by decide,?_⟩
  change prime 5000+2 = prime 40*prime 60
  exact (congrArg (fun z : ℕ => z+2) p48611).trans ((by decide : 48611+2 = 173*281).trans (congrArg₂ Nat.mul p173 p281).symm)
def inputs : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 20]
theorem every (n : ℕ) (hn : n ∈ inputs) : Holds n := by
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst n; exact case1
  · subst n; exact case2
  · subst n; exact case3
  · subst n; exact case4
  · subst n; exact case5
  · subst n; exact case6
  · subst n; exact case7
  · subst n; exact case8
  · subst n; exact case9
  · subst n; exact case10
  · subst n; exact case11
  · subst n; exact case12
  · subst n; exact case16
  · subst n; exact case20
end A257926Finite.Subset200000
