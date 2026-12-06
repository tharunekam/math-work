module
prelude
public import RectangleArithmetic

@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SunA154258.HardRectangle.C1
open SunA154258.HardRectangle

def n : Nat := 439265460831476874967850940870723082001369143617463737206008436602136819097649921359161146055572442721040338927749185146758943880833504316756218900977479877004560192260481263188022077930528107970341129055789189148696333581361731
def p : Nat := 439265460831476874967850940870723082001369143617463737206008436602136819097649921359161146055572442721040338927749185146758943880833504316756218900977479877004560192260481263188022077930528107970341129055789128639868468700643329
def z : Nat := 50695160074241792845807881587964374477240391908636755918577621907905837092575254983364064878012866438182187134546409780101204251707669601007728405182286092524834719268762708141069956706454693775891035142546313215402649585039162
theorem repeated_squaring : squares p z 386 = p-1 := by decide +kernel
theorem size_bound : p < (2^387+1)^2 := by decide +kernel
theorem prime_shape : 2 ≤ p ∧ p%2=1 := by decide +kernel
theorem winning_shift : n = p + (fastFib 2 + fastFib 49 * fastFib 49) := by decide +kernel

private def row_0 : List Nat := [41,2,31,5,2,271,7,2,5,107,2,97,89,2,7,139,2,13,5,2,13,13,2,5,31,2,61,61,2,61,7,2,13,5,2,13,41,2,5,41,2,137,149,2,59,13,2]
private theorem verified_0 (t : Fin 47) : ∃ d, covered n 2 (t.val+2) d = true := by
  have h : checkRow n 2 2 row_0 = true := by decide +kernel
  have len : row_0.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 2 row_0 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_1 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_1 (t : Fin 47) : ∃ d, covered n 3 (t.val+2) d = true := by
  have h : checkRow n 3 2 row_1 = true := by decide +kernel
  have len : row_1.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 3 row_1 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_2 : List Nat := [17,2,3,59,2,223,3,2,11,97,2,61,47,2,3,17,2,17,3,2,23,23,2,23,23,2,3,37,2,47,3,2,17,17,2,17,17,2,3,43,2,61,3,2,23,23,2]
private theorem verified_2 (t : Fin 47) : ∃ d, covered n 4 (t.val+2) d = true := by
  have h : checkRow n 4 2 row_2 = true := by decide +kernel
  have len : row_2.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 4 row_2 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_3 : List Nat := [3,2,11,3,2,3,5,2,3,3,2,3,3,2,11,3,2,3,157,2,3,3,2,3,3,2,5,3,2,3,5,2,3,3,2,3,3,2,29,3,2,3,11,2,3,3,2]
private theorem verified_3 (t : Fin 47) : ∃ d, covered n 5 (t.val+2) d = true := by
  have h : checkRow n 5 2 row_3 = true := by decide +kernel
  have len : row_3.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 5 row_3 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_4 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_4 (t : Fin 47) : ∃ d, covered n 6 (t.val+2) d = true := by
  have h : checkRow n 6 2 row_4 = true := by decide +kernel
  have len : row_4.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 6 row_4 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_5 : List Nat := [11,2,7,17,2,13,11,2,151,11,2,17,13,2,103,37,2,11,7,2,11,17,2,53,53,2,7,11,2,11,11,2,139,13,2,179,11,2,19,11,2,211,7,2,131,59,2]
private theorem verified_5 (t : Fin 47) : ∃ d, covered n 7 (t.val+2) d = true := by
  have h : checkRow n 7 2 row_5 = true := by decide +kernel
  have len : row_5.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 7 row_5 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_6 : List Nat := [7,2,3,5,2,7,3,2,5,193,2,11,7,2,3,7,2,19,3,2,7,7,2,5,7,2,3,233,2,7,3,2,7,5,2,11,7,2,3,7,2,11,3,2,7,7,2]
private theorem verified_6 (t : Fin 47) : ∃ d, covered n 8 (t.val+2) d = true := by
  have h : checkRow n 8 2 row_6 = true := by decide +kernel
  have len : row_6.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 8 row_6 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_7 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_7 (t : Fin 47) : ∃ d, covered n 9 (t.val+2) d = true := by
  have h : checkRow n 9 2 row_7 = true := by decide +kernel
  have len : row_7.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 9 row_7 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_8 : List Nat := [5,2,7,11,2,53,5,2,29,5,2,269,227,2,137,127,2,5,7,2,5,83,2,11,113,2,5,5,2,5,5,2,79,11,2,131,5,2,71,5,2,263,7,2,29,53,2]
private theorem verified_8 (t : Fin 47) : ∃ d, covered n 10 (t.val+2) d = true := by
  have h : checkRow n 10 2 row_8 = true := by decide +kernel
  have len : row_8.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 10 row_8 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_9 : List Nat := [3,2,19,3,2,3,37,2,3,3,2,3,3,2,43,3,2,3,47,2,3,3,2,3,3,2,43,3,2,3,19,2,3,3,2,3,3,2,19,3,2,3,47,2,3,3,2]
private theorem verified_9 (t : Fin 47) : ∃ d, covered n 11 (t.val+2) d = true := by
  have h : checkRow n 11 2 row_9 = true := by decide +kernel
  have len : row_9.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 11 row_9 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_10 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_10 (t : Fin 47) : ∃ d, covered n 12 (t.val+2) d = true := by
  have h : checkRow n 12 2 row_10 = true := by decide +kernel
  have len : row_10.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 12 row_10 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_11 : List Nat := [3,2,17,3,2,3,11,2,3,3,2,3,3,2,13,3,2,3,71,2,3,3,2,3,3,2,11,3,2,3,11,2,3,3,2,3,3,2,13,3,2,3,13,2,3,3,2]
private theorem verified_11 (t : Fin 47) : ∃ d, covered n 13 (t.val+2) d = true := by
  have h : checkRow n 13 2 row_11 = true := by decide +kernel
  have len : row_11.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 13 row_11 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_12 : List Nat := [3,2,5,3,2,3,29,2,3,3,2,3,3,2,5,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,223,2,3,3,2,3,3,2,11,3,2,3,5,2,3,3,2]
private theorem verified_12 (t : Fin 47) : ∃ d, covered n 14 (t.val+2) d = true := by
  have h : checkRow n 14 2 row_12 = true := by decide +kernel
  have len : row_12.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 14 row_12 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_13 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_13 (t : Fin 47) : ∃ d, covered n 15 (t.val+2) d = true := by
  have h : checkRow n 15 2 row_13 = true := by decide +kernel
  have len : row_13.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 15 row_13 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_14 : List Nat := [7,2,3,181,2,5,3,2,7,43,2,5,5,2,3,5,2,47,3,2,7,5,2,7,5,2,3,13,2,7,3,2,5,47,2,5,7,2,3,7,2,5,3,2,5,5,2]
private theorem verified_14 (t : Fin 47) : ∃ d, covered n 16 (t.val+2) d = true := by
  have h : checkRow n 16 2 row_14 = true := by decide +kernel
  have len : row_14.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 16 row_14 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_15 : List Nat := [11,2,5,31,2,5,7,2,127,11,2,5,5,2,5,5,2,11,83,2,11,5,2,29,5,2,11,11,2,11,7,2,5,31,2,5,11,2,7,11,2,5,5,2,5,5,2]
private theorem verified_15 (t : Fin 47) : ∃ d, covered n 17 (t.val+2) d = true := by
  have h : checkRow n 17 2 row_15 = true := by decide +kernel
  have len : row_15.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 17 row_15 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_16 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_16 (t : Fin 47) : ∃ d, covered n 18 (t.val+2) d = true := by
  have h : checkRow n 18 2 row_16 = true := by decide +kernel
  have len : row_16.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 18 row_16 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_17 : List Nat := [3,2,23,3,2,3,127,2,3,3,2,3,3,2,29,3,2,3,5,2,3,3,2,3,3,2,23,3,2,3,67,2,3,3,2,3,3,2,5,3,2,3,23,2,3,3,2]
private theorem verified_17 (t : Fin 47) : ∃ d, covered n 19 (t.val+2) d = true := by
  have h : checkRow n 19 2 row_17 = true := by decide +kernel
  have len : row_17.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 19 row_17 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_18 : List Nat := [5,2,3,11,2,173,3,2,197,5,2,71,89,2,3,43,2,5,3,2,5,23,2,11,23,2,3,5,2,5,3,2,251,11,2,127,5,2,3,5,2,167,3,2,23,23,2]
private theorem verified_18 (t : Fin 47) : ∃ d, covered n 20 (t.val+2) d = true := by
  have h : checkRow n 20 2 row_18 = true := by decide +kernel
  have len : row_18.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 20 row_18 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_19 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_19 (t : Fin 47) : ∃ d, covered n 21 (t.val+2) d = true := by
  have h : checkRow n 21 2 row_19 = true := by decide +kernel
  have len : row_19.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 21 row_19 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_20 : List Nat := [3,2,83,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,5,2,3,3,2,3,3,2,67,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,173,2,3,3,2]
private theorem verified_20 (t : Fin 47) : ∃ d, covered n 22 (t.val+2) d = true := by
  have h : checkRow n 22 2 row_20 = true := by decide +kernel
  have len : row_20.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 22 row_20 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_21 : List Nat := [11,2,5,97,2,5,11,2,47,11,2,5,5,2,5,5,2,11,7,2,11,5,2,19,5,2,7,11,2,11,11,2,5,137,2,5,11,2,17,11,2,5,5,2,5,5,2]
private theorem verified_21 (t : Fin 47) : ∃ d, covered n 23 (t.val+2) d = true := by
  have h : checkRow n 23 2 row_21 = true := by decide +kernel
  have len : row_21.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 23 row_21 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_22 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_22 (t : Fin 47) : ∃ d, covered n 24 (t.val+2) d = true := by
  have h : checkRow n 24 2 row_22 = true := by decide +kernel
  have len : row_22.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 24 row_22 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_23 : List Nat := [5,2,7,101,2,59,5,2,89,5,2,89,11,2,11,29,2,5,7,2,5,43,2,29,11,2,5,5,2,5,5,2,11,89,2,71,5,2,19,5,2,257,7,2,11,127,2]
private theorem verified_23 (t : Fin 47) : ∃ d, covered n 25 (t.val+2) d = true := by
  have h : checkRow n 25 2 row_23 = true := by decide +kernel
  have len : row_23.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 25 row_23 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_24 : List Nat := [13,2,7,17,2,73,79,2,163,89,2,13,59,2,13,19,2,19,7,2,89,17,2,59,13,2,7,13,2,17,197,2,19,19,2,19,19,2,13,13,2,13,7,2,61,61,2]
private theorem verified_24 (t : Fin 47) : ∃ d, covered n 26 (t.val+2) d = true := by
  have h : checkRow n 26 2 row_24 = true := by decide +kernel
  have len : row_24.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 26 row_24 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_25 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_25 (t : Fin 47) : ∃ d, covered n 27 (t.val+2) d = true := by
  have h : checkRow n 27 2 row_25 = true := by decide +kernel
  have len : row_25.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 27 row_25 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_26 : List Nat := [61,2,3,5,2,11,3,2,5,7,2,7,13,2,3,11,2,7,3,2,29,11,2,5,41,2,3,7,2,17,3,2,29,5,2,7,181,2,3,17,2,7,3,2,41,11,2]
private theorem verified_26 (t : Fin 47) : ∃ d, covered n 28 (t.val+2) d = true := by
  have h : checkRow n 28 2 row_26 = true := by decide +kernel
  have len : row_26.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 28 row_26 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_27 : List Nat := [3,2,19,3,2,3,13,2,3,3,2,3,3,2,131,3,2,3,13,2,3,3,2,3,3,2,23,3,2,3,19,2,3,3,2,3,3,2,19,3,2,3,23,2,3,3,2]
private theorem verified_27 (t : Fin 47) : ∃ d, covered n 29 (t.val+2) d = true := by
  have h : checkRow n 29 2 row_27 = true := by decide +kernel
  have len : row_27.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 29 row_27 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_28 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_28 (t : Fin 47) : ∃ d, covered n 30 (t.val+2) d = true := by
  have h : checkRow n 30 2 row_28 = true := by decide +kernel
  have len : row_28.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 30 row_28 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_29 : List Nat := [199,2,31,37,2,17,7,2,17,17,2,239,131,2,7,29,2,109,199,2,43,167,2,17,17,2,17,17,2,29,7,2,31,109,2,53,163,2,7,79,2,17,17,2,17,17,2]
private theorem verified_29 (t : Fin 47) : ∃ d, covered n 31 (t.val+2) d = true := by
  have h : checkRow n 31 2 row_29 = true := by decide +kernel
  have len : row_29.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 31 row_29 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_30 : List Nat := [7,2,3,19,2,7,3,2,7,139,2,19,7,2,3,7,2,23,3,2,7,7,2,7,7,2,3,23,2,7,3,2,7,37,2,107,7,2,3,7,2,23,3,2,7,7,2]
private theorem verified_30 (t : Fin 47) : ∃ d, covered n 32 (t.val+2) d = true := by
  have h : checkRow n 32 2 row_30 = true := by decide +kernel
  have len : row_30.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 32 row_30 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_31 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_31 (t : Fin 47) : ∃ d, covered n 33 (t.val+2) d = true := by
  have h : checkRow n 33 2 row_31 = true := by decide +kernel
  have len : row_31.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 33 row_31 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_32 : List Nat := [83,2,5,103,2,5,7,2,11,71,2,5,5,2,5,5,2,101,11,2,31,5,2,107,5,2,19,37,2,101,7,2,5,43,2,5,31,2,7,151,2,5,5,2,5,5,2]
private theorem verified_32 (t : Fin 47) : ∃ d, covered n 34 (t.val+2) d = true := by
  have h : checkRow n 34 2 row_32 = true := by decide +kernel
  have len : row_32.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 34 row_32 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_33 : List Nat := [3,2,11,3,2,3,5,2,3,3,2,3,3,2,11,3,2,3,199,2,3,3,2,3,3,2,5,3,2,3,5,2,3,3,2,3,3,2,113,3,2,3,11,2,3,3,2]
private theorem verified_33 (t : Fin 47) : ∃ d, covered n 35 (t.val+2) d = true := by
  have h : checkRow n 35 2 row_33 = true := by decide +kernel
  have len : row_33.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 35 row_33 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_34 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_34 (t : Fin 47) : ∃ d, covered n 36 (t.val+2) d = true := by
  have h : checkRow n 36 2 row_34 = true := by decide +kernel
  have len : row_34.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 36 row_34 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_35 : List Nat := [3,2,5,3,2,3,11,2,3,3,2,3,3,2,5,3,2,3,41,2,3,3,2,3,3,2,11,3,2,3,11,2,3,3,2,3,3,2,29,3,2,3,5,2,3,3,2]
private theorem verified_35 (t : Fin 47) : ∃ d, covered n 37 (t.val+2) d = true := by
  have h : checkRow n 37 2 row_35 = true := by decide +kernel
  have len : row_35.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 37 row_35 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_36 : List Nat := [3,2,29,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,113,2,3,3,2,3,3,2,109,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,191,2,3,3,2]
private theorem verified_36 (t : Fin 47) : ∃ d, covered n 38 (t.val+2) d = true := by
  have h : checkRow n 38 2 row_36 = true := by decide +kernel
  have len : row_36.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 38 row_36 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_37 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_37 (t : Fin 47) : ∃ d, covered n 39 (t.val+2) d = true := by
  have h : checkRow n 39 2 row_37 = true := by decide +kernel
  have len : row_37.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 39 row_37 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_38 : List Nat := [5,2,3,11,2,7,3,2,7,5,2,241,7,2,3,7,2,5,3,2,5,7,2,7,7,2,3,5,2,5,3,2,7,11,2,13,5,2,3,5,2,23,3,2,7,7,2]
private theorem verified_38 (t : Fin 47) : ∃ d, covered n 40 (t.val+2) d = true := by
  have h : checkRow n 40 2 row_38 = true := by decide +kernel
  have len : row_38.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 40 row_38 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_39 : List Nat := [13,2,7,5,2,17,17,2,5,17,2,13,103,2,13,71,2,41,5,2,41,31,2,5,13,2,7,13,2,73,107,2,67,5,2,31,41,2,5,13,2,13,7,2,17,17,2]
private theorem verified_39 (t : Fin 47) : ∃ d, covered n 41 (t.val+2) d = true := by
  have h : checkRow n 41 2 row_39 = true := by decide +kernel
  have len : row_39.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 41 row_39 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_40 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_40 (t : Fin 47) : ∃ d, covered n 42 (t.val+2) d = true := by
  have h : checkRow n 42 2 row_40 = true := by decide +kernel
  have len : row_40.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 42 row_40 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_41 : List Nat := [3,2,5,3,2,3,11,2,3,3,2,3,3,2,5,3,2,3,41,2,3,3,2,3,3,2,11,3,2,3,11,2,3,3,2,3,3,2,13,3,2,3,5,2,3,3,2]
private theorem verified_41 (t : Fin 47) : ∃ d, covered n 43 (t.val+2) d = true := by
  have h : checkRow n 43 2 row_41 = true := by decide +kernel
  have len : row_41.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 43 row_41 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_42 : List Nat := [13,2,3,7,2,53,3,2,11,7,2,7,47,2,3,19,2,7,3,2,157,191,2,193,13,2,3,7,2,47,3,2,19,7,2,7,19,2,3,13,2,7,3,2,47,47,2]
private theorem verified_42 (t : Fin 47) : ∃ d, covered n 44 (t.val+2) d = true := by
  have h : checkRow n 44 2 row_42 = true := by decide +kernel
  have len : row_42.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 44 row_42 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_43 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_43 (t : Fin 47) : ∃ d, covered n 45 (t.val+2) d = true := by
  have h : checkRow n 45 2 row_43 = true := by decide +kernel
  have len : row_43.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 45 row_43 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_44 : List Nat := [3,2,7,3,2,3,89,2,3,3,2,3,3,2,37,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,73,2,3,3,2,3,3,2,67,3,2,3,7,2,3,3,2]
private theorem verified_44 (t : Fin 47) : ∃ d, covered n 46 (t.val+2) d = true := by
  have h : checkRow n 46 2 row_44 = true := by decide +kernel
  have len : row_44.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 46 row_44 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_45 : List Nat := [11,2,19,31,2,229,7,2,67,11,2,29,19,2,7,139,2,11,73,2,11,149,2,31,29,2,11,11,2,11,7,2,37,31,2,79,11,2,7,11,2,29,29,2,31,37,2]
private theorem verified_45 (t : Fin 47) : ∃ d, covered n 47 (t.val+2) d = true := by
  have h : checkRow n 47 2 row_45 = true := by decide +kernel
  have len : row_45.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 47 row_45 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_46 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_46 (t : Fin 47) : ∃ d, covered n 48 (t.val+2) d = true := by
  have h : checkRow n 48 2 row_46 = true := by decide +kernel
  have len : row_46.length = 47 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 48 row_46 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

theorem finite_cover (s t : Fin 47) : ∃ d, covered n (s.val+2) (t.val+2) d = true := by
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
  | v + 47, h => omega

#print axioms repeated_squaring
#print axioms finite_cover
end SunA154258.HardRectangle.C1
