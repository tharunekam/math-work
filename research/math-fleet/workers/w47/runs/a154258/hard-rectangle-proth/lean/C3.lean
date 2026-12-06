module
prelude
public import RectangleArithmetic

@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SunA154258.HardRectangle.C3
open SunA154258.HardRectangle

def n : Nat := 767333869810333464622825965065420009015812499552490528571989165624015313151499476698738865348588035847641224675351161992545261612500780229863324070955059303218398963528768933482267031769471251557042412450119853367951206499877586241359061380224995919706774955551033268673272317422553187275835128516097185346136427608982518180792988542421763953908158238146798672329757042019
def p : Nat := 767333869810333464622825965065420009015812499552490528571989165624015313151499476698738865348588035847641224675351161992545261612500780229863324070955059303218398963528768933482267031769471251557042412450119853367951206499877586241359061380224995919706774955551033268673272317422553187275835128516097185346136427608982518180792988542421763953257690933096852139884379373569
def z : Nat := 195805297118947218608469574011406988028029833196338433321341773359342257323171126479480391197748046717451988915315032269226094891617216040353868246118997679841961698754217976732658118942140345802870190596551762535726773433954906749463496477797706750126361327729187307624778789239812407734679075289873139745400197308113127240066235833701644366525279017168816410482999258277
theorem repeated_squaring : squares p z 623 = p-1 := by decide +kernel
theorem size_bound : p < (2^624+1)^2 := by decide +kernel
theorem prime_shape : 2 ≤ p ∧ p%2=1 := by decide +kernel
theorem winning_shift : n = p + (fastFib 2 + fastFib 73 * fastFib 73) := by decide +kernel

private def row_0 : List Nat := [11,2,31,239,2,17,7,2,17,11,2,73,29,2,7,383,2,11,199,2,11,67,2,17,17,2,11,11,2,11,7,2,31,439,2,71,11,2,7,11,2,17,17,2,17,17,2,11,101,2,11,131,2,59,7,2,11,11,2,11,11,2,7,17,2,191,11,2,29,11,2]
private theorem verified_0 (t : Fin 71) : ∃ d, covered n 2 (t.val+2) d = true := by
  have h : checkRow n 2 2 row_0 = true := by decide +kernel
  have len : row_0.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 2 row_0 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_1 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_1 (t : Fin 71) : ∃ d, covered n 3 (t.val+2) d = true := by
  have h : checkRow n 3 2 row_1 = true := by decide +kernel
  have len : row_1.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 3 row_1 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_2 : List Nat := [5,2,3,307,2,23,3,2,13,5,2,433,47,2,3,23,2,5,3,2,5,109,2,67,89,2,3,5,2,5,3,2,47,263,2,113,5,2,3,5,2,67,3,2,13,47,2,5,47,2,3,179,2,23,3,2,5,5,2,5,5,2,3,23,2,271,3,2,89,5,2]
private theorem verified_2 (t : Fin 71) : ∃ d, covered n 4 (t.val+2) d = true := by
  have h : checkRow n 4 2 row_2 = true := by decide +kernel
  have len : row_2.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 4 row_2 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_3 : List Nat := [3,2,5,3,2,3,53,2,3,3,2,3,3,2,5,3,2,3,113,2,3,3,2,3,3,2,71,3,2,3,337,2,3,3,2,3,3,2,43,3,2,3,5,2,3,3,2,3,3,2,251,3,2,3,5,2,3,3,2,3,3,2,5,3,2,3,223,2,3,3,2]
private theorem verified_3 (t : Fin 71) : ∃ d, covered n 5 (t.val+2) d = true := by
  have h : checkRow n 5 2 row_3 = true := by decide +kernel
  have len : row_3.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 5 row_3 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_4 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_4 (t : Fin 71) : ∃ d, covered n 6 (t.val+2) d = true := by
  have h : checkRow n 6 2 row_4 = true := by decide +kernel
  have len : row_4.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 6 row_4 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_5 : List Nat := [5,2,7,13,2,37,5,2,11,5,2,89,19,2,131,233,2,5,7,2,5,13,2,79,103,2,5,5,2,5,5,2,13,89,2,13,5,2,11,5,2,43,7,2,43,13,2,5,11,2,5,79,2,173,73,2,5,5,2,5,5,2,13,13,2,71,5,2,11,5,2]
private theorem verified_5 (t : Fin 71) : ∃ d, covered n 7 (t.val+2) d = true := by
  have h : checkRow n 7 2 row_5 = true := by decide +kernel
  have len : row_5.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 7 row_5 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_6 : List Nat := [7,2,3,11,2,7,3,2,7,13,2,61,7,2,3,7,2,19,3,2,7,7,2,7,7,2,3,89,2,7,3,2,7,11,2,19,7,2,3,7,2,61,3,2,7,7,2,7,7,2,3,13,2,7,3,2,7,13,2,43,7,2,3,7,2,13,3,2,7,7,2]
private theorem verified_6 (t : Fin 71) : ∃ d, covered n 8 (t.val+2) d = true := by
  have h : checkRow n 8 2 row_6 = true := by decide +kernel
  have len : row_6.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 8 row_6 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_7 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_7 (t : Fin 71) : ∃ d, covered n 9 (t.val+2) d = true := by
  have h : checkRow n 9 2 row_7 = true := by decide +kernel
  have len : row_7.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 9 row_7 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_8 : List Nat := [347,2,5,23,2,5,67,2,13,29,2,5,5,2,5,5,2,23,7,2,149,5,2,29,5,2,7,23,2,29,13,2,5,137,2,5,13,2,73,83,2,5,5,2,5,5,2,73,37,2,7,5,2,241,5,2,131,29,2,431,59,2,5,173,2,5,7,2,83,59,2]
private theorem verified_8 (t : Fin 71) : ∃ d, covered n 10 (t.val+2) d = true := by
  have h : checkRow n 10 2 row_8 = true := by decide +kernel
  have len : row_8.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 10 row_8 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_9 : List Nat := [3,2,19,3,2,3,11,2,3,3,2,3,3,2,13,3,2,3,5,2,3,3,2,3,3,2,11,3,2,3,11,2,3,3,2,3,3,2,5,3,2,3,13,2,3,3,2,3,3,2,11,3,2,3,149,2,3,3,2,3,3,2,127,3,2,3,11,2,3,3,2]
private theorem verified_9 (t : Fin 71) : ∃ d, covered n 11 (t.val+2) d = true := by
  have h : checkRow n 11 2 row_9 = true := by decide +kernel
  have len : row_9.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 11 row_9 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_10 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_10 (t : Fin 71) : ∃ d, covered n 12 (t.val+2) d = true := by
  have h : checkRow n 12 2 row_10 = true := by decide +kernel
  have len : row_10.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 12 row_10 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_11 : List Nat := [3,2,41,3,2,3,5,2,3,3,2,3,3,2,31,3,2,3,11,2,3,3,2,3,3,2,5,3,2,3,5,2,3,3,2,3,3,2,11,3,2,3,31,2,3,3,2,3,3,2,5,3,2,3,13,2,3,3,2,3,3,2,41,3,2,3,5,2,3,3,2]
private theorem verified_11 (t : Fin 71) : ∃ d, covered n 13 (t.val+2) d = true := by
  have h : checkRow n 13 2 row_11 = true := by decide +kernel
  have len : row_11.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 13 row_11 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_12 : List Nat := [3,2,7,3,2,3,13,2,3,3,2,3,3,2,29,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,37,2,3,3,2,3,3,2,29,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,61,2,3,3,2,3,3,2,13,3,2,3,7,2,3,3,2]
private theorem verified_12 (t : Fin 71) : ∃ d, covered n 14 (t.val+2) d = true := by
  have h : checkRow n 14 2 row_12 = true := by decide +kernel
  have len : row_12.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 14 row_12 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_13 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_13 (t : Fin 71) : ∃ d, covered n 15 (t.val+2) d = true := by
  have h : checkRow n 15 2 row_13 = true := by decide +kernel
  have len : row_13.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 15 row_13 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_14 : List Nat := [7,2,3,97,2,7,3,2,7,17,2,47,7,2,3,7,2,47,3,2,7,7,2,7,7,2,3,17,2,7,3,2,7,13,2,151,7,2,3,7,2,17,3,2,7,7,2,7,7,2,3,229,2,7,3,2,7,197,2,17,7,2,3,7,2,37,3,2,7,7,2]
private theorem verified_14 (t : Fin 71) : ∃ d, covered n 16 (t.val+2) d = true := by
  have h : checkRow n 16 2 row_14 = true := by decide +kernel
  have len : row_14.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 16 row_14 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_15 : List Nat := [13,2,61,31,2,223,7,2,11,211,2,13,31,2,7,17,2,17,11,2,23,23,2,23,13,2,37,13,2,211,7,2,17,17,2,17,17,2,7,13,2,13,13,2,23,23,2,23,11,2,17,17,2,13,7,2,13,59,2,37,331,2,7,31,2,83,13,2,11,13,2]
private theorem verified_15 (t : Fin 71) : ∃ d, covered n 17 (t.val+2) d = true := by
  have h : checkRow n 17 2 row_15 = true := by decide +kernel
  have len : row_15.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 17 row_15 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_16 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_16 (t : Fin 71) : ∃ d, covered n 18 (t.val+2) d = true := by
  have h : checkRow n 18 2 row_16 = true := by decide +kernel
  have len : row_16.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 18 row_16 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_17 : List Nat := [3,2,139,3,2,3,11,2,3,3,2,3,3,2,17,3,2,3,17,2,3,3,2,3,3,2,11,3,2,3,11,2,3,3,2,3,3,2,317,3,2,3,199,2,3,3,2,3,3,2,11,3,2,3,17,2,3,3,2,3,3,2,191,3,2,3,11,2,3,3,2]
private theorem verified_17 (t : Fin 71) : ∃ d, covered n 19 (t.val+2) d = true := by
  have h : checkRow n 19 2 row_17 = true := by decide +kernel
  have len : row_17.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 19 row_17 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_18 : List Nat := [17,2,3,59,2,5,3,2,233,37,2,5,5,2,3,5,2,17,3,2,103,5,2,227,5,2,3,151,2,23,3,2,5,17,2,5,17,2,3,23,2,5,3,2,5,5,2,37,421,2,3,5,2,17,3,2,353,181,2,163,179,2,3,23,2,5,3,2,17,17,2]
private theorem verified_18 (t : Fin 71) : ∃ d, covered n 20 (t.val+2) d = true := by
  have h : checkRow n 20 2 row_18 = true := by decide +kernel
  have len : row_18.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 20 row_18 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_19 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_19 (t : Fin 71) : ∃ d, covered n 21 (t.val+2) d = true := by
  have h : checkRow n 21 2 row_19 = true := by decide +kernel
  have len : row_19.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 21 row_19 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_20 : List Nat := [3,2,29,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,67,2,3,3,2,3,3,2,11,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,61,2,3,3,2,3,3,2,11,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,11,2,3,3,2]
private theorem verified_20 (t : Fin 71) : ∃ d, covered n 22 (t.val+2) d = true := by
  have h : checkRow n 22 2 row_20 = true := by decide +kernel
  have len : row_20.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 22 row_20 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_21 : List Nat := [199,2,7,29,2,19,337,2,11,19,2,113,23,2,229,173,2,29,7,2,47,29,2,19,47,2,7,19,2,139,79,2,23,43,2,29,23,2,11,193,2,19,7,2,79,19,2,97,11,2,7,43,2,211,283,2,23,359,2,19,23,2,199,19,2,199,7,2,11,179,2]
private theorem verified_21 (t : Fin 71) : ∃ d, covered n 23 (t.val+2) d = true := by
  have h : checkRow n 23 2 row_21 = true := by decide +kernel
  have len : row_21.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 23 row_21 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_22 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_22 (t : Fin 71) : ∃ d, covered n 24 (t.val+2) d = true := by
  have h : checkRow n 24 2 row_22 = true := by decide +kernel
  have len : row_22.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 24 row_22 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_23 : List Nat := [41,2,5,61,2,5,59,2,23,113,2,5,5,2,5,5,2,41,7,2,19,5,2,61,5,2,7,73,2,79,19,2,5,61,2,5,23,2,19,41,2,5,5,2,5,5,2,113,19,2,7,5,2,61,5,2,19,41,2,41,23,2,5,61,2,5,7,2,257,157,2]
private theorem verified_23 (t : Fin 71) : ∃ d, covered n 25 (t.val+2) d = true := by
  have h : checkRow n 25 2 row_23 = true := by decide +kernel
  have len : row_23.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 25 row_23 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_24 : List Nat := [5,2,7,271,2,13,5,2,23,5,2,137,13,2,19,19,2,5,7,2,5,41,2,53,53,2,5,5,2,5,5,2,19,13,2,19,5,2,37,5,2,41,7,2,97,167,2,5,79,2,5,19,2,19,13,2,5,5,2,5,5,2,373,313,2,139,5,2,13,5,2]
private theorem verified_24 (t : Fin 71) : ∃ d, covered n 26 (t.val+2) d = true := by
  have h : checkRow n 26 2 row_24 = true := by decide +kernel
  have len : row_24.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 26 row_24 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_25 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_25 (t : Fin 71) : ∃ d, covered n 27 (t.val+2) d = true := by
  have h : checkRow n 27 2 row_25 = true := by decide +kernel
  have len : row_25.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 27 row_25 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_26 : List Nat := [29,2,3,7,2,223,3,2,293,7,2,7,367,2,3,109,2,7,3,2,13,13,2,11,29,2,3,7,2,73,3,2,13,7,2,7,167,2,3,29,2,7,3,2,59,13,2,71,13,2,3,7,2,11,3,2,29,7,2,7,13,2,3,11,2,7,3,2,43,29,2]
private theorem verified_26 (t : Fin 71) : ∃ d, covered n 28 (t.val+2) d = true := by
  have h : checkRow n 28 2 row_26 = true := by decide +kernel
  have len : row_26.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 28 row_26 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_27 : List Nat := [3,2,19,3,2,3,11,2,3,3,2,3,3,2,59,3,2,3,5,2,3,3,2,3,3,2,11,3,2,3,11,2,3,3,2,3,3,2,5,3,2,3,101,2,3,3,2,3,3,2,11,3,2,3,29,2,3,3,2,3,3,2,31,3,2,3,11,2,3,3,2]
private theorem verified_27 (t : Fin 71) : ∃ d, covered n 29 (t.val+2) d = true := by
  have h : checkRow n 29 2 row_27 = true := by decide +kernel
  have len : row_27.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 29 row_27 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_28 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_28 (t : Fin 71) : ∃ d, covered n 30 (t.val+2) d = true := by
  have h : checkRow n 30 2 row_28 = true := by decide +kernel
  have len : row_28.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 30 row_28 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_29 : List Nat := [11,2,31,5,2,19,7,2,5,11,2,37,59,2,7,197,2,11,5,2,11,23,2,5,23,2,11,11,2,11,7,2,31,5,2,167,11,2,5,11,2,19,59,2,23,19,2,11,5,2,11,281,2,5,7,2,11,11,2,11,11,2,7,5,2,97,11,2,5,11,2]
private theorem verified_29 (t : Fin 71) : ∃ d, covered n 31 (t.val+2) d = true := by
  have h : checkRow n 31 2 row_29 = true := by decide +kernel
  have len : row_29.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 31 row_29 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_30 : List Nat := [7,2,3,5,2,7,3,2,5,11,2,19,7,2,3,7,2,11,3,2,7,7,2,5,7,2,3,11,2,7,3,2,7,5,2,23,7,2,3,7,2,353,3,2,7,7,2,7,5,2,3,157,2,5,3,2,7,11,2,11,7,2,3,5,2,19,3,2,5,7,2]
private theorem verified_30 (t : Fin 71) : ∃ d, covered n 32 (t.val+2) d = true := by
  have h : checkRow n 32 2 row_30 = true := by decide +kernel
  have len : row_30.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 32 row_30 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_31 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_31 (t : Fin 71) : ∃ d, covered n 33 (t.val+2) d = true := by
  have h : checkRow n 33 2 row_31 = true := by decide +kernel
  have len : row_31.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 33 row_31 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_32 : List Nat := [17,2,103,139,2,163,7,2,19,13,2,127,137,2,7,13,2,17,17,2,31,41,2,13,19,2,19,73,2,13,7,2,17,17,2,17,17,2,7,139,2,41,19,2,19,193,2,227,149,2,17,13,2,17,7,2,139,13,2,211,19,2,7,83,2,13,31,2,17,17,2]
private theorem verified_32 (t : Fin 71) : ∃ d, covered n 34 (t.val+2) d = true := by
  have h : checkRow n 34 2 row_32 = true := by decide +kernel
  have len : row_32.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 34 row_32 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_33 : List Nat := [3,2,5,3,2,3,13,2,3,3,2,3,3,2,5,3,2,3,13,2,3,3,2,3,3,2,17,3,2,3,107,2,3,3,2,3,3,2,107,3,2,3,5,2,3,3,2,3,3,2,409,3,2,3,5,2,3,3,2,3,3,2,5,3,2,3,107,2,3,3,2]
private theorem verified_33 (t : Fin 71) : ∃ d, covered n 35 (t.val+2) d = true := by
  have h : checkRow n 35 2 row_33 = true := by decide +kernel
  have len : row_33.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 35 row_33 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_34 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_34 (t : Fin 71) : ∃ d, covered n 36 (t.val+2) d = true := by
  have h : checkRow n 36 2 row_34 = true := by decide +kernel
  have len : row_34.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 36 row_34 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_35 : List Nat := [3,2,107,3,2,3,17,2,3,3,2,3,3,2,53,3,2,3,11,2,3,3,2,3,3,2,17,3,2,3,89,2,3,3,2,3,3,2,11,3,2,3,17,2,3,3,2,3,3,2,277,3,2,3,89,2,3,3,2,3,3,2,17,3,2,3,107,2,3,3,2]
private theorem verified_35 (t : Fin 71) : ∃ d, covered n 37 (t.val+2) d = true := by
  have h : checkRow n 37 2 row_35 = true := by decide +kernel
  have len : row_35.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 37 row_35 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_36 : List Nat := [3,2,13,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,5,2,3,3,2,3,3,2,17,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,17,2,3,3,2,3,3,2,13,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,37,2,3,3,2]
private theorem verified_36 (t : Fin 71) : ∃ d, covered n 38 (t.val+2) d = true := by
  have h : checkRow n 38 2 row_36 = true := by decide +kernel
  have len : row_36.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 38 row_36 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_37 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_37 (t : Fin 71) : ∃ d, covered n 39 (t.val+2) d = true := by
  have h : checkRow n 39 2 row_37 = true := by decide +kernel
  have len : row_37.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 39 row_37 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_38 : List Nat := [7,2,3,307,2,5,3,2,7,23,2,5,5,2,3,5,2,241,3,2,7,5,2,7,5,2,3,71,2,7,3,2,5,23,2,5,7,2,3,7,2,5,3,2,5,5,2,7,7,2,3,5,2,7,3,2,7,23,2,23,7,2,3,7,2,5,3,2,7,7,2]
private theorem verified_38 (t : Fin 71) : ∃ d, covered n 40 (t.val+2) d = true := by
  have h : checkRow n 40 2 row_38 = true := by decide +kernel
  have len : row_38.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 40 row_38 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_39 : List Nat := [11,2,7,137,2,13,11,2,47,11,2,331,13,2,191,37,2,11,7,2,11,31,2,19,43,2,7,11,2,11,11,2,53,13,2,31,11,2,277,11,2,19,7,2,283,19,2,11,109,2,7,31,2,37,13,2,11,11,2,11,11,2,107,19,2,31,7,2,13,11,2]
private theorem verified_39 (t : Fin 71) : ∃ d, covered n 41 (t.val+2) d = true := by
  have h : checkRow n 41 2 row_39 = true := by decide +kernel
  have len : row_39.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 41 row_39 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_40 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_40 (t : Fin 71) : ∃ d, covered n 42 (t.val+2) d = true := by
  have h : checkRow n 42 2 row_40 = true := by decide +kernel
  have len : row_40.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 42 row_40 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_41 : List Nat := [3,2,19,3,2,3,401,2,3,3,2,3,3,2,31,3,2,3,11,2,3,3,2,3,3,2,13,3,2,3,19,2,3,3,2,3,3,2,11,3,2,3,31,2,3,3,2,3,3,2,47,3,2,3,13,2,3,3,2,3,3,2,61,3,2,3,19,2,3,3,2]
private theorem verified_41 (t : Fin 71) : ∃ d, covered n 43 (t.val+2) d = true := by
  have h : checkRow n 43 2 row_41 = true := by decide +kernel
  have len : row_41.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 43 row_41 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_42 : List Nat := [5,2,3,7,2,13,3,2,107,5,2,7,13,2,3,19,2,5,3,2,5,277,2,43,107,2,3,5,2,5,3,2,19,7,2,7,5,2,3,5,2,7,3,2,47,47,2,5,47,2,3,7,2,19,3,2,5,5,2,5,5,2,3,47,2,7,3,2,13,5,2]
private theorem verified_42 (t : Fin 71) : ∃ d, covered n 44 (t.val+2) d = true := by
  have h : checkRow n 44 2 row_42 = true := by decide +kernel
  have len : row_42.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 44 row_42 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_43 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_43 (t : Fin 71) : ∃ d, covered n 45 (t.val+2) d = true := by
  have h : checkRow n 45 2 row_43 = true := by decide +kernel
  have len : row_43.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 45 row_43 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_44 : List Nat := [3,2,7,3,2,3,5,2,3,3,2,3,3,2,157,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,5,2,3,3,2,3,3,2,311,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,53,2,3,3,2,3,3,2,109,3,2,3,5,2,3,3,2]
private theorem verified_44 (t : Fin 71) : ∃ d, covered n 46 (t.val+2) d = true := by
  have h : checkRow n 46 2 row_44 = true := by decide +kernel
  have len : row_44.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 46 row_44 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_45 : List Nat := [5,2,19,29,2,103,5,2,11,5,2,109,19,2,7,13,2,5,11,2,5,29,2,13,43,2,5,5,2,5,5,2,379,31,2,29,5,2,7,5,2,173,31,2,31,29,2,5,11,2,5,13,2,31,7,2,5,5,2,5,5,2,7,29,2,13,5,2,11,5,2]
private theorem verified_45 (t : Fin 71) : ∃ d, covered n 47 (t.val+2) d = true := by
  have h : checkRow n 47 2 row_45 = true := by decide +kernel
  have len : row_45.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 47 row_45 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_46 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_46 (t : Fin 71) : ∃ d, covered n 48 (t.val+2) d = true := by
  have h : checkRow n 48 2 row_46 = true := by decide +kernel
  have len : row_46.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 48 row_46 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_47 : List Nat := [11,2,151,5,2,19,7,2,5,11,2,401,37,2,7,67,2,11,5,2,11,13,2,5,67,2,11,11,2,11,7,2,13,5,2,13,11,2,5,11,2,19,71,2,151,13,2,11,5,2,11,31,2,5,7,2,11,11,2,11,11,2,7,5,2,31,11,2,5,11,2]
private theorem verified_47 (t : Fin 71) : ∃ d, covered n 49 (t.val+2) d = true := by
  have h : checkRow n 49 2 row_47 = true := by decide +kernel
  have len : row_47.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 49 row_47 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_48 : List Nat := [101,2,5,19,2,5,7,2,29,97,2,5,5,2,5,5,2,83,269,2,61,5,2,89,5,2,127,103,2,19,7,2,5,193,2,5,29,2,7,19,2,5,5,2,5,5,2,19,157,2,29,5,2,107,5,2,419,19,2,191,311,2,5,83,2,5,61,2,173,179,2]
private theorem verified_48 (t : Fin 71) : ∃ d, covered n 50 (t.val+2) d = true := by
  have h : checkRow n 50 2 row_48 = true := by decide +kernel
  have len : row_48.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 50 row_48 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_49 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_49 (t : Fin 71) : ∃ d, covered n 51 (t.val+2) d = true := by
  have h : checkRow n 51 2 row_49 = true := by decide +kernel
  have len : row_49.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 51 row_49 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_50 : List Nat := [11,2,3,5,2,17,3,2,5,11,2,71,109,2,3,23,2,11,3,2,11,233,2,5,17,2,3,11,2,11,3,2,181,5,2,89,11,2,3,11,2,17,3,2,17,17,2,11,5,2,3,29,2,5,3,2,11,11,2,11,11,2,3,5,2,29,3,2,5,11,2]
private theorem verified_50 (t : Fin 71) : ∃ d, covered n 52 (t.val+2) d = true := by
  have h : checkRow n 52 2 row_50 = true := by decide +kernel
  have len : row_50.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 52 row_50 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_51 : List Nat := [3,2,41,3,2,3,5,2,3,3,2,3,3,2,17,3,2,3,11,2,3,3,2,3,3,2,5,3,2,3,5,2,3,3,2,3,3,2,11,3,2,3,41,2,3,3,2,3,3,2,5,3,2,3,17,2,3,3,2,3,3,2,41,3,2,3,5,2,3,3,2]
private theorem verified_51 (t : Fin 71) : ∃ d, covered n 53 (t.val+2) d = true := by
  have h : checkRow n 53 2 row_51 = true := by decide +kernel
  have len : row_51.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 53 row_51 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_52 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_52 (t : Fin 71) : ∃ d, covered n 54 (t.val+2) d = true := by
  have h : checkRow n 54 2 row_52 = true := by decide +kernel
  have len : row_52.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 54 row_52 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_53 : List Nat := [17,2,5,241,2,5,229,2,47,37,2,5,5,2,5,5,2,17,7,2,41,5,2,83,5,2,7,181,2,349,79,2,5,17,2,5,17,2,151,41,2,5,5,2,5,5,2,37,367,2,7,5,2,17,5,2,41,41,2,41,41,2,5,37,2,5,7,2,17,17,2]
private theorem verified_53 (t : Fin 71) : ∃ d, covered n 55 (t.val+2) d = true := by
  have h : checkRow n 55 2 row_53 = true := by decide +kernel
  have len : row_53.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 55 row_53 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_54 : List Nat := [7,2,3,13,2,7,3,2,7,47,2,29,7,2,3,7,2,13,3,2,7,7,2,7,7,2,3,29,2,7,3,2,7,17,2,13,7,2,3,7,2,29,3,2,7,7,2,7,7,2,3,17,2,7,3,2,7,47,2,13,7,2,3,7,2,79,3,2,7,7,2]
private theorem verified_54 (t : Fin 71) : ∃ d, covered n 56 (t.val+2) d = true := by
  have h : checkRow n 56 2 row_54 = true := by decide +kernel
  have len : row_54.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 56 row_54 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_55 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_55 (t : Fin 71) : ∃ d, covered n 57 (t.val+2) d = true := by
  have h : checkRow n 57 2 row_55 = true := by decide +kernel
  have len : row_55.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 57 row_55 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_56 : List Nat := [281,2,7,5,2,89,67,2,5,443,2,347,29,2,43,107,2,23,5,2,283,37,2,5,101,2,7,23,2,277,103,2,257,5,2,89,131,2,5,43,2,23,7,2,113,43,2,53,5,2,7,23,2,5,29,2,281,53,2,37,233,2,59,5,2,23,7,2,5,283,2]
private theorem verified_56 (t : Fin 71) : ∃ d, covered n 58 (t.val+2) d = true := by
  have h : checkRow n 58 2 row_56 = true := by decide +kernel
  have len : row_56.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 58 row_56 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_57 : List Nat := [3,2,31,3,2,3,11,2,3,3,2,3,3,2,83,3,2,3,263,2,3,3,2,3,3,2,11,3,2,3,11,2,3,3,2,3,3,2,239,3,2,3,163,2,3,3,2,3,3,2,11,3,2,3,31,2,3,3,2,3,3,2,31,3,2,3,11,2,3,3,2]
private theorem verified_57 (t : Fin 71) : ∃ d, covered n 59 (t.val+2) d = true := by
  have h : checkRow n 59 2 row_57 = true := by decide +kernel
  have len : row_57.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 59 row_57 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_58 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_58 (t : Fin 71) : ∃ d, covered n 60 (t.val+2) d = true := by
  have h : checkRow n 60 2 row_58 = true := by decide +kernel
  have len : row_58.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 60 row_58 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_59 : List Nat := [3,2,19,3,2,3,11,2,3,3,2,3,3,2,157,3,2,3,73,2,3,3,2,3,3,2,11,3,2,3,11,2,3,3,2,3,3,2,19,3,2,3,359,2,3,3,2,3,3,2,11,3,2,3,31,2,3,3,2,3,3,2,31,3,2,3,11,2,3,3,2]
private theorem verified_59 (t : Fin 71) : ∃ d, covered n 61 (t.val+2) d = true := by
  have h : checkRow n 61 2 row_59 = true := by decide +kernel
  have len : row_59.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 61 row_59 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_60 : List Nat := [3,2,7,3,2,3,11,2,3,3,2,3,3,2,19,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,11,2,3,3,2,3,3,2,89,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,19,2,3,3,2,3,3,2,31,3,2,3,7,2,3,3,2]
private theorem verified_60 (t : Fin 71) : ∃ d, covered n 62 (t.val+2) d = true := by
  have h : checkRow n 62 2 row_60 = true := by decide +kernel
  have len : row_60.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 62 row_60 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_61 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_61 (t : Fin 71) : ∃ d, covered n 63 (t.val+2) d = true := by
  have h : checkRow n 63 2 row_61 = true := by decide +kernel
  have len : row_61.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 63 row_61 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_62 : List Nat := [5,2,3,71,2,7,3,2,7,5,2,47,7,2,3,7,2,5,3,2,5,7,2,7,7,2,3,5,2,5,3,2,7,47,2,277,5,2,3,5,2,53,3,2,7,7,2,5,7,2,3,13,2,7,3,2,5,5,2,5,5,2,3,7,2,13,3,2,7,5,2]
private theorem verified_62 (t : Fin 71) : ∃ d, covered n 64 (t.val+2) d = true := by
  have h : checkRow n 64 2 row_62 = true := by decide +kernel
  have len : row_62.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 64 row_62 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_63 : List Nat := [23,2,5,29,2,5,7,2,241,13,2,5,5,2,5,5,2,29,199,2,19,5,2,13,5,2,67,211,2,13,7,2,5,43,2,5,41,2,7,41,2,5,5,2,5,5,2,23,19,2,421,5,2,211,5,2,19,13,2,29,41,2,5,29,2,5,19,2,23,23,2]
private theorem verified_63 (t : Fin 71) : ∃ d, covered n 65 (t.val+2) d = true := by
  have h : checkRow n 65 2 row_63 = true := by decide +kernel
  have len : row_63.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 65 row_63 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_64 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_64 (t : Fin 71) : ∃ d, covered n 66 (t.val+2) d = true := by
  have h : checkRow n 66 2 row_64 = true := by decide +kernel
  have len : row_64.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 66 row_64 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_65 : List Nat := [3,2,41,3,2,3,5,2,3,3,2,3,3,2,13,3,2,3,11,2,3,3,2,3,3,2,5,3,2,3,5,2,3,3,2,3,3,2,11,3,2,3,13,2,3,3,2,3,3,2,5,3,2,3,41,2,3,3,2,3,3,2,41,3,2,3,5,2,3,3,2]
private theorem verified_65 (t : Fin 71) : ∃ d, covered n 67 (t.val+2) d = true := by
  have h : checkRow n 67 2 row_65 = true := by decide +kernel
  have len : row_65.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 67 row_65 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_66 : List Nat := [47,2,3,11,2,23,3,2,251,101,2,19,47,2,3,23,2,193,3,2,53,19,2,11,389,2,3,269,2,19,3,2,47,11,2,149,397,2,3,19,2,61,3,2,47,47,2,19,47,2,3,71,2,11,3,2,127,19,2,101,47,2,3,11,2,19,3,2,127,59,2]
private theorem verified_66 (t : Fin 71) : ∃ d, covered n 68 (t.val+2) d = true := by
  have h : checkRow n 68 2 row_66 = true := by decide +kernel
  have len : row_66.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 68 row_66 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_67 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_67 (t : Fin 71) : ∃ d, covered n 69 (t.val+2) d = true := by
  have h : checkRow n 69 2 row_67 = true := by decide +kernel
  have len : row_67.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 69 row_67 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_68 : List Nat := [3,2,5,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,13,2,3,3,2,3,3,2,19,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,5,2,3,3,2,3,3,2,17,3,2,3,5,2,3,3,2,3,3,2,5,3,2,3,29,2,3,3,2]
private theorem verified_68 (t : Fin 71) : ∃ d, covered n 70 (t.val+2) d = true := by
  have h : checkRow n 70 2 row_68 = true := by decide +kernel
  have len : row_68.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 70 row_68 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_69 : List Nat := [11,2,7,5,2,13,11,2,5,11,2,313,13,2,53,113,2,11,5,2,11,31,2,5,17,2,7,11,2,11,11,2,23,5,2,31,11,2,5,11,2,17,7,2,17,17,2,11,5,2,7,31,2,5,13,2,11,11,2,11,11,2,17,5,2,31,7,2,5,11,2]
private theorem verified_69 (t : Fin 71) : ∃ d, covered n 71 (t.val+2) d = true := by
  have h : checkRow n 71 2 row_69 = true := by decide +kernel
  have len : row_69.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 71 row_69 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_70 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_70 (t : Fin 71) : ∃ d, covered n 72 (t.val+2) d = true := by
  have h : checkRow n 72 2 row_70 = true := by decide +kernel
  have len : row_70.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 72 row_70 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

theorem finite_cover (s t : Fin 71) : ∃ d, covered n (s.val+2) (t.val+2) d = true := by
  obtain ⟨v,hv⟩ := s
  match v, hv with
  | 0, _ => exact verified_0 t
  | 1, _ => exact verified_1 t
  | 2, _ => exact verified_2 t
  | 3, _ => exact verified_3 t
  | 4, _ => exact verified_4 t
  | 5, _ => exact verified_5 t
  | 6, _ => exact verified_6 t
  | 7, _ => exact verified_7 t
  | 8, _ => exact verified_8 t
  | 9, _ => exact verified_9 t
  | 10, _ => exact verified_10 t
  | 11, _ => exact verified_11 t
  | 12, _ => exact verified_12 t
  | 13, _ => exact verified_13 t
  | 14, _ => exact verified_14 t
  | 15, _ => exact verified_15 t
  | 16, _ => exact verified_16 t
  | 17, _ => exact verified_17 t
  | 18, _ => exact verified_18 t
  | 19, _ => exact verified_19 t
  | 20, _ => exact verified_20 t
  | 21, _ => exact verified_21 t
  | 22, _ => exact verified_22 t
  | 23, _ => exact verified_23 t
  | 24, _ => exact verified_24 t
  | 25, _ => exact verified_25 t
  | 26, _ => exact verified_26 t
  | 27, _ => exact verified_27 t
  | 28, _ => exact verified_28 t
  | 29, _ => exact verified_29 t
  | 30, _ => exact verified_30 t
  | 31, _ => exact verified_31 t
  | 32, _ => exact verified_32 t
  | 33, _ => exact verified_33 t
  | 34, _ => exact verified_34 t
  | 35, _ => exact verified_35 t
  | 36, _ => exact verified_36 t
  | 37, _ => exact verified_37 t
  | 38, _ => exact verified_38 t
  | 39, _ => exact verified_39 t
  | 40, _ => exact verified_40 t
  | 41, _ => exact verified_41 t
  | 42, _ => exact verified_42 t
  | 43, _ => exact verified_43 t
  | 44, _ => exact verified_44 t
  | 45, _ => exact verified_45 t
  | 46, _ => exact verified_46 t
  | 47, _ => exact verified_47 t
  | 48, _ => exact verified_48 t
  | 49, _ => exact verified_49 t
  | 50, _ => exact verified_50 t
  | 51, _ => exact verified_51 t
  | 52, _ => exact verified_52 t
  | 53, _ => exact verified_53 t
  | 54, _ => exact verified_54 t
  | 55, _ => exact verified_55 t
  | 56, _ => exact verified_56 t
  | 57, _ => exact verified_57 t
  | 58, _ => exact verified_58 t
  | 59, _ => exact verified_59 t
  | 60, _ => exact verified_60 t
  | 61, _ => exact verified_61 t
  | 62, _ => exact verified_62 t
  | 63, _ => exact verified_63 t
  | 64, _ => exact verified_64 t
  | 65, _ => exact verified_65 t
  | 66, _ => exact verified_66 t
  | 67, _ => exact verified_67 t
  | 68, _ => exact verified_68 t
  | 69, _ => exact verified_69 t
  | 70, _ => exact verified_70 t
  | v + 71, h => omega

#print axioms repeated_squaring
#print axioms finite_cover
end SunA154258.HardRectangle.C3
