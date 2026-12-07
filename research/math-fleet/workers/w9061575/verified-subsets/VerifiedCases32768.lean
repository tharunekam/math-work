import PrimeIndex
import PrefixBlock00
import PrefixBlock01
import PrefixBlock02
import PrefixBlock03
import PrefixBlock04
import PrefixBlock05
import PrefixBlock06
import PrefixBlock07
namespace A257926Finite.Subset32768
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
private theorem p113 : prime 30 = 113 := by
  apply prime_at_of_count (index := 30) (p := 113) (by norm_num1)
  have h : PrefixBlock00.value 113 = 30-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 113 (by decide)).trans h
private theorem p131 : prime 32 = 131 := by
  apply prime_at_of_count (index := 32) (p := 131) (by norm_num1)
  have h : PrefixBlock00.value 131 = 32-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 131 (by decide)).trans h
private theorem p281 : prime 60 = 281 := by
  apply prime_at_of_count (index := 60) (p := 281) (by norm_num1)
  have h : PrefixBlock00.value 281 = 60-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 281 (by decide)).trans h
private theorem p619 : prime 114 = 619 := by
  apply prime_at_of_count (index := 114) (p := 619) (by norm_num1)
  have h : PrefixBlock00.value 619 = 114-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 619 (by decide)).trans h
private theorem p2447 : prime 363 = 2447 := by
  apply prime_at_of_count (index := 363) (p := 2447) (by norm_num1)
  have h : PrefixBlock00.value 2447 = 363-1 := by decide +kernel
  exact (PrefixBlock00.checked b0 2447 (by decide)).trans h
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
private theorem case8 : Holds 8 := by
  refine ⟨175,3,4,by decide,by decide,by decide,?_⟩
  change prime 1400+2 = prime 24*prime 32
  exact (congrArg (fun z : ℕ => z+2) p11657).trans ((by decide : 11657+2 = 89*131).trans (congrArg₂ Nat.mul p89 p131).symm)
private theorem case11 : Holds 11 := by
  refine ⟨33,1,2,by decide,by decide,by decide,?_⟩
  change prime 363+2 = prime 11*prime 22
  exact (congrArg (fun z : ℕ => z+2) p2447).trans ((by decide : 2447+2 = 31*79).trans (congrArg₂ Nat.mul p31 p79).symm)
def inputs : List ℕ := [1, 2, 3, 4, 5, 6, 8, 11]
theorem every (n : ℕ) (hn : n ∈ inputs) : Holds n := by
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with h | h | h | h | h | h | h | h
  · subst n; exact case1
  · subst n; exact case2
  · subst n; exact case3
  · subst n; exact case4
  · subst n; exact case5
  · subst n; exact case6
  · subst n; exact case8
  · subst n; exact case11
end A257926Finite.Subset32768
