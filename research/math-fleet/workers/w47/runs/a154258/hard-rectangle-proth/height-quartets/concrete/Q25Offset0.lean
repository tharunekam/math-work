module
prelude
public import Q25Prime
@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SunA154258.QuartetConcrete.Q25Offset0
open SunA154258.HardRectangle

def n : Nat := 40507918823832808374430368337365996535367977490079472811021794190493554376184054272164947009751126546075175755574387486236361926062649509572031417758653841294837554529447549360182490131073724719656613413344953141951391851028396276158306106570781161669339883623392941337806534424906012635255663779564491683970140967246580892788317618447665648193821740917802292796750770963331650616413138413787526407740891115146952305442
theorem winning_shift : n = SunA154258.QuartetConcrete.Q25Prime.p + (fastFib 48 + fastFib 23 * fastFib 23) := by decide +kernel

private def row_2 : List Nat := [2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,31,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2]
private theorem verified_2 (t : Fin 46) : ∃ d, covered n 2 (t.val+2) d = true := by
  have h : checkRow n 2 2 row_2 = true := by decide +kernel
  have len : row_2.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 2 row_2 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_3 : List Nat := [7,0,3,5,0,7,3,0,5,17,0,163,7,0,3,7,0,347,3,0,7,7,0,5,7,0,3,17,0,7,3,0,7,5,0,193,7,0,3,7,0,17,3,0,7,7]
private theorem verified_3 (t : Fin 46) : ∃ d, covered n 3 (t.val+2) d = true := by
  have h : checkRow n 3 2 row_3 = true := by decide +kernel
  have len : row_3.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 3 row_3 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_4 : List Nat := [2,5,2,2,5,2,2,83,2,2,191,2,2,79,2,2,41,2,2,41,2,2,5,2,2,5,2,2,31,2,2,5,2,2,5,2,2,41,2,2,41,2,2,97,2,2]
private theorem verified_4 (t : Fin 46) : ∃ d, covered n 4 (t.val+2) d = true := by
  have h : checkRow n 4 2 row_4 = true := by decide +kernel
  have len : row_4.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 4 row_4 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_5 : List Nat := [2,11,2,2,17,2,2,59,2,2,3,2,2,37,2,2,19,2,2,307,2,2,3,2,2,11,2,2,17,2,2,11,2,2,3,2,2,13,2,2,17,2,2,13,2,2]
private theorem verified_5 (t : Fin 46) : ∃ d, covered n 5 (t.val+2) d = true := by
  have h : checkRow n 5 2 row_5 = true := by decide +kernel
  have len : row_5.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 5 row_5 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_6 : List Nat := [11,0,3,37,0,5,3,0,181,11,0,5,5,0,3,5,0,11,3,0,11,5,0,73,5,0,3,11,0,11,3,0,5,109,0,5,11,0,3,11,0,5,3,0,5,5]
private theorem verified_6 (t : Fin 46) : ∃ d, covered n 6 (t.val+2) d = true := by
  have h : checkRow n 6 2 row_6 = true := by decide +kernel
  have len : row_6.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 6 row_6 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_7 : List Nat := [2,3,2,2,3,2,2,3,2,2,47,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2]
private theorem verified_7 (t : Fin 46) : ∃ d, covered n 7 (t.val+2) d = true := by
  have h : checkRow n 7 2 row_7 = true := by decide +kernel
  have len : row_7.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 7 row_7 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_8 : List Nat := [2,229,2,2,149,2,2,5,2,2,5,2,2,13,2,2,5,2,2,5,2,2,37,2,2,13,2,2,13,2,2,47,2,2,311,2,2,5,2,2,5,2,2,67,2,2]
private theorem verified_8 (t : Fin 46) : ∃ d, covered n 8 (t.val+2) d = true := by
  have h : checkRow n 8 2 row_8 = true := by decide +kernel
  have len : row_8.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 8 row_8 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_9 : List Nat := [3,0,19,3,0,3,23,0,3,3,0,3,3,0,13,3,0,3,17,0,3,3,0,3,3,0,29,3,0,3,19,0,3,3,0,3,3,0,13,3,0,3,13,0,3,3]
private theorem verified_9 (t : Fin 46) : ∃ d, covered n 9 (t.val+2) d = true := by
  have h : checkRow n 9 2 row_9 = true := by decide +kernel
  have len : row_9.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 9 row_9 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_10 : List Nat := [2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2]
private theorem verified_10 (t : Fin 46) : ∃ d, covered n 10 (t.val+2) d = true := by
  have h : checkRow n 10 2 row_10 = true := by decide +kernel
  have len : row_10.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 10 row_10 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_11 : List Nat := [2,359,2,2,23,2,2,73,2,2,3,2,2,31,2,2,23,2,2,487,2,2,3,2,2,499,2,2,23,2,2,97,2,2,3,2,2,103,2,2,23,2,2,31,2,2]
private theorem verified_11 (t : Fin 46) : ∃ d, covered n 11 (t.val+2) d = true := by
  have h : checkRow n 11 2 row_11 = true := by decide +kernel
  have len : row_11.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 11 row_11 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_12 : List Nat := [271,0,23,113,0,31,29,0,101,23,0,23,463,0,43,139,0,37,23,0,29,31,0,107,103,0,23,139,0,67,367,0,29,23,0,23,37,0,101,43,0,113,23,0,191,43]
private theorem verified_12 (t : Fin 46) : ∃ d, covered n 12 (t.val+2) d = true := by
  have h : checkRow n 12 2 row_12 = true := by decide +kernel
  have len : row_12.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 12 row_12 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_13 : List Nat := [2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,151,2,2,3,2,2,5,2,2,7,2,2,5,2,2,3,2,2,7,2,2,7,2,2,29,2,2]
private theorem verified_13 (t : Fin 46) : ∃ d, covered n 13 (t.val+2) d = true := by
  have h : checkRow n 13 2 row_13 = true := by decide +kernel
  have len : row_13.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 13 row_13 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_14 : List Nat := [2,7,2,2,197,2,2,23,2,2,3,2,2,5,2,2,13,2,2,7,2,2,3,2,2,7,2,2,5,2,2,23,2,2,3,2,2,23,2,2,401,2,2,5,2,2]
private theorem verified_14 (t : Fin 46) : ∃ d, covered n 14 (t.val+2) d = true := by
  have h : checkRow n 14 2 row_14 = true := by decide +kernel
  have len : row_14.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 14 row_14 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_15 : List Nat := [3,0,7,3,0,3,43,0,3,3,0,3,3,0,41,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,241,0,3,3,0,3,3,0,103,3,0,3,7,0,3,3]
private theorem verified_15 (t : Fin 46) : ∃ d, covered n 15 (t.val+2) d = true := by
  have h : checkRow n 15 2 row_15 = true := by decide +kernel
  have len : row_15.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 15 row_15 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_16 : List Nat := [2,29,2,2,43,2,2,11,2,2,11,2,2,5,2,2,11,2,2,11,2,2,139,2,2,17,2,2,5,2,2,479,2,2,17,2,2,11,2,2,11,2,2,5,2,2]
private theorem verified_16 (t : Fin 46) : ∃ d, covered n 16 (t.val+2) d = true := by
  have h : checkRow n 16 2 row_16 = true := by decide +kernel
  have len : row_16.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 16 row_16 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_17 : List Nat := [2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,59,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2]
private theorem verified_17 (t : Fin 46) : ∃ d, covered n 17 (t.val+2) d = true := by
  have h : checkRow n 17 2 row_17 = true := by decide +kernel
  have len : row_17.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 17 row_17 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_18 : List Nat := [3,0,7,3,0,3,13,0,3,3,0,3,3,0,17,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,53,0,3,3,0,3,3,0,131,3,0,3,7,0,3,3]
private theorem verified_18 (t : Fin 46) : ∃ d, covered n 18 (t.val+2) d = true := by
  have h : checkRow n 18 2 row_18 = true := by decide +kernel
  have len : row_18.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 18 row_18 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_19 : List Nat := [2,19,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,2,13,2,2,7,2,2,7,2,2,3,2,2,5,2,2,5,2,2,31,2,2]
private theorem verified_19 (t : Fin 46) : ∃ d, covered n 19 (t.val+2) d = true := by
  have h : checkRow n 19 2 row_19 = true := by decide +kernel
  have len : row_19.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 19 row_19 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_20 : List Nat := [2,13,2,2,11,2,2,61,2,2,149,2,2,19,2,2,83,2,2,19,2,2,7,2,2,47,2,2,109,2,2,19,2,2,11,2,2,13,2,2,337,2,2,13,2,2]
private theorem verified_20 (t : Fin 46) : ∃ d, covered n 20 (t.val+2) d = true := by
  have h : checkRow n 20 2 row_20 = true := by decide +kernel
  have len : row_20.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 20 row_20 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_21 : List Nat := [5,0,3,61,0,41,3,0,13,5,0,41,67,0,3,73,0,5,3,0,5,199,0,61,229,0,3,5,0,5,3,0,89,43,0,179,5,0,3,5,0,199,3,0,13,41]
private theorem verified_21 (t : Fin 46) : ∃ d, covered n 21 (t.val+2) d = true := by
  have h : checkRow n 21 2 row_21 = true := by decide +kernel
  have len : row_21.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 21 row_21 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_22 : List Nat := [2,13,2,2,337,2,2,5,2,2,3,2,2,17,2,2,5,2,2,5,2,2,3,2,2,41,2,2,193,2,2,17,2,2,3,2,2,5,2,2,5,2,2,13,2,2]
private theorem verified_22 (t : Fin 46) : ∃ d, covered n 22 (t.val+2) d = true := by
  have h : checkRow n 22 2 row_22 = true := by decide +kernel
  have len : row_22.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 22 row_22 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_23 : List Nat := [2,3,2,2,3,2,2,3,2,2,89,2,2,3,2,2,3,2,2,3,2,2,199,2,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,3,2,2,3,2,2]
private theorem verified_23 (t : Fin 46) : ∃ d, covered n 23 (t.val+2) d = true := by
  have h : checkRow n 23 2 row_23 = true := by decide +kernel
  have len : row_23.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 23 row_23 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_24 : List Nat := [199,0,5,13,0,5,13,0,89,107,0,5,5,0,5,5,0,13,13,0,13,5,0,107,5,0,233,179,0,89,17,0,5,89,0,5,59,0,17,73,0,5,5,0,5,5]
private theorem verified_24 (t : Fin 46) : ∃ d, covered n 24 (t.val+2) d = true := by
  have h : checkRow n 24 2 row_24 = true := by decide +kernel
  have len : row_24.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 24 row_24 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_25 : List Nat := [2,3,2,2,3,2,2,3,2,2,47,2,2,3,2,2,3,2,2,3,2,2,41,2,2,3,2,2,3,2,2,3,2,2,41,2,2,3,2,2,3,2,2,3,2,2]
private theorem verified_25 (t : Fin 46) : ∃ d, covered n 25 (t.val+2) d = true := by
  have h : checkRow n 25 2 row_25 = true := by decide +kernel
  have len : row_25.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 25 row_25 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_26 : List Nat := [2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2]
private theorem verified_26 (t : Fin 46) : ∃ d, covered n 26 (t.val+2) d = true := by
  have h : checkRow n 26 2 row_26 = true := by decide +kernel
  have len : row_26.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 26 row_26 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_27 : List Nat := [17,0,3,43,0,5,3,0,47,29,0,5,5,0,3,5,0,17,3,0,19,5,0,29,5,0,3,31,0,29,3,0,5,17,0,5,17,0,3,67,0,5,3,0,5,5]
private theorem verified_27 (t : Fin 46) : ∃ d, covered n 27 (t.val+2) d = true := by
  have h : checkRow n 27 2 row_27 = true := by decide +kernel
  have len : row_27.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 27 row_27 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_28 : List Nat := [2,31,2,2,19,2,2,5,2,2,5,2,2,41,2,2,5,2,2,5,2,2,13,2,2,31,2,2,19,2,2,31,2,2,59,2,2,5,2,2,5,2,2,41,2,2]
private theorem verified_28 (t : Fin 46) : ∃ d, covered n 28 (t.val+2) d = true := by
  have h : checkRow n 28 2 row_28 = true := by decide +kernel
  have len : row_28.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 28 row_28 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_29 : List Nat := [2,29,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,127,2,2,3,2,2,313,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,29,2,2]
private theorem verified_29 (t : Fin 46) : ∃ d, covered n 29 (t.val+2) d = true := by
  have h : checkRow n 29 2 row_29 = true := by decide +kernel
  have len : row_29.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 29 row_29 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_30 : List Nat := [79,0,3,7,0,227,3,0,131,7,0,7,11,0,3,29,0,7,3,0,17,103,0,29,11,0,3,7,0,29,3,0,11,7,0,7,157,0,3,61,0,7,3,0,11,157]
private theorem verified_30 (t : Fin 46) : ∃ d, covered n 30 (t.val+2) d = true := by
  have h : checkRow n 30 2 row_30 = true := by decide +kernel
  have len : row_30.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 30 row_30 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_31 : List Nat := [2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2]
private theorem verified_31 (t : Fin 46) : ∃ d, covered n 31 (t.val+2) d = true := by
  have h : checkRow n 31 2 row_31 = true := by decide +kernel
  have len : row_31.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 31 row_31 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_32 : List Nat := [2,17,2,2,31,2,2,79,2,2,23,2,2,17,2,2,433,2,2,17,2,2,31,2,2,83,2,2,173,2,2,17,2,2,23,2,2,17,2,2,151,2,2,41,2,2]
private theorem verified_32 (t : Fin 46) : ∃ d, covered n 32 (t.val+2) d = true := by
  have h : checkRow n 32 2 row_32 = true := by decide +kernel
  have len : row_32.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 32 row_32 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_33 : List Nat := [3,0,5,3,0,3,17,0,3,3,0,3,3,0,5,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,31,0,3,3,0,3,3,0,37,3,0,3,5,0,3,3]
private theorem verified_33 (t : Fin 46) : ∃ d, covered n 33 (t.val+2) d = true := by
  have h : checkRow n 33 2 row_33 = true := by decide +kernel
  have len : row_33.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 33 row_33 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_34 : List Nat := [2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,73,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2]
private theorem verified_34 (t : Fin 46) : ∃ d, covered n 34 (t.val+2) d = true := by
  have h : checkRow n 34 2 row_34 = true := by decide +kernel
  have len : row_34.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 34 row_34 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_35 : List Nat := [2,11,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,19,2,2,3,2,2,11,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,17,2,2]
private theorem verified_35 (t : Fin 46) : ∃ d, covered n 35 (t.val+2) d = true := by
  have h : checkRow n 35 2 row_35 = true := by decide +kernel
  have len : row_35.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 35 row_35 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_36 : List Nat := [11,0,71,5,0,59,7,0,5,11,0,13,61,0,7,17,0,11,5,0,11,107,0,5,13,0,11,11,0,11,7,0,17,5,0,17,11,0,5,11,0,13,13,0,61,61]
private theorem verified_36 (t : Fin 46) : ∃ d, covered n 36 (t.val+2) d = true := by
  have h : checkRow n 36 2 row_36 = true := by decide +kernel
  have len : row_36.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 36 row_36 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_37 : List Nat := [2,19,2,2,23,2,2,17,2,2,3,2,2,5,2,2,17,2,2,19,2,2,3,2,2,13,2,2,5,2,2,19,2,2,3,2,2,19,2,2,23,2,2,5,2,2]
private theorem verified_37 (t : Fin 46) : ∃ d, covered n 37 (t.val+2) d = true := by
  have h : checkRow n 37 2 row_37 = true := by decide +kernel
  have len : row_37.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 37 row_37 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_38 : List Nat := [2,19,2,2,317,2,2,17,2,2,3,2,2,19,2,2,17,2,2,19,2,2,3,2,2,17,2,2,73,2,2,19,2,2,3,2,2,19,2,2,59,2,2,17,2,2]
private theorem verified_38 (t : Fin 46) : ∃ d, covered n 38 (t.val+2) d = true := by
  have h : checkRow n 38 2 row_38 = true := by decide +kernel
  have len : row_38.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 38 row_38 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_39 : List Nat := [3,0,47,3,0,3,5,0,3,3,0,3,3,0,23,3,0,3,43,0,3,3,0,3,3,0,5,3,0,3,5,0,3,3,0,3,3,0,23,3,0,3,17,0,3,3]
private theorem verified_39 (t : Fin 46) : ∃ d, covered n 39 (t.val+2) d = true := by
  have h : checkRow n 39 2 row_39 = true := by decide +kernel
  have len : row_39.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 39 row_39 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_40 : List Nat := [2,41,2,2,11,2,2,67,2,2,23,2,2,47,2,2,43,2,2,89,2,2,11,2,2,211,2,2,37,2,2,47,2,2,11,2,2,311,2,2,89,2,2,89,2,2]
private theorem verified_40 (t : Fin 46) : ∃ d, covered n 40 (t.val+2) d = true := by
  have h : checkRow n 40 2 row_40 = true := by decide +kernel
  have len : row_40.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 40 row_40 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_41 : List Nat := [2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,3,2,2,3,2,2]
private theorem verified_41 (t : Fin 46) : ∃ d, covered n 41 (t.val+2) d = true := by
  have h : checkRow n 41 2 row_41 = true := by decide +kernel
  have len : row_41.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 41 row_41 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_42 : List Nat := [3,0,13,3,0,3,5,0,3,3,0,3,3,0,149,3,0,3,37,0,3,3,0,3,3,0,5,3,0,3,5,0,3,3,0,3,3,0,379,3,0,3,263,0,3,3]
private theorem verified_42 (t : Fin 46) : ∃ d, covered n 42 (t.val+2) d = true := by
  have h : checkRow n 42 2 row_42 = true := by decide +kernel
  have len : row_42.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 42 row_42 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_43 : List Nat := [2,29,2,2,79,2,2,347,2,2,3,2,2,5,2,2,467,2,2,137,2,2,3,2,2,241,2,2,5,2,2,277,2,2,3,2,2,29,2,2,59,2,2,5,2,2]
private theorem verified_43 (t : Fin 46) : ∃ d, covered n 43 (t.val+2) d = true := by
  have h : checkRow n 43 2 row_43 = true := by decide +kernel
  have len : row_43.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 43 row_43 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_44 : List Nat := [2,5,2,2,5,2,2,181,2,2,53,2,2,107,2,2,23,2,2,41,2,2,5,2,2,5,2,2,23,2,2,5,2,2,5,2,2,29,2,2,23,2,2,29,2,2]
private theorem verified_44 (t : Fin 46) : ∃ d, covered n 44 (t.val+2) d = true := by
  have h : checkRow n 44 2 row_44 = true := by decide +kernel
  have len : row_44.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 44 row_44 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_45 : List Nat := [7,0,3,97,0,7,3,0,7,61,0,11,7,0,3,7,0,17,3,0,7,7,0,7,7,0,3,37,0,7,3,0,7,17,0,11,7,0,3,7,0,11,3,0,7,7]
private theorem verified_45 (t : Fin 46) : ∃ d, covered n 45 (t.val+2) d = true := by
  have h : checkRow n 45 2 row_45 = true := by decide +kernel
  have len : row_45.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 45 row_45 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_46 : List Nat := [2,5,2,2,5,2,2,11,2,2,3,2,2,71,2,2,11,2,2,7,2,2,3,2,2,5,2,2,19,2,2,5,2,2,3,2,2,11,2,2,11,2,2,7,2,2]
private theorem verified_46 (t : Fin 46) : ∃ d, covered n 46 (t.val+2) d = true := by
  have h : checkRow n 46 2 row_46 = true := by decide +kernel
  have len : row_46.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 46 row_46 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_47 : List Nat := [2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2]
private theorem verified_47 (t : Fin 46) : ∃ d, covered n 47 (t.val+2) d = true := by
  have h : checkRow n 47 2 row_47 = true := by decide +kernel
  have len : row_47.length = 46 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 47 row_47 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

theorem finite_cover (s t : Fin 46) : ∃ d, covered n (s.val+2) (t.val+2) d = true := by
  obtain ⟨v,hv⟩ := s
  match v, hv with
  | 0, _ => exact verified_2 t
  | 1, _ => exact verified_3 t
  | 2, _ => exact verified_4 t
  | 3, _ => exact verified_5 t
  | 4, _ => exact verified_6 t
  | 5, _ => exact verified_7 t
  | 6, _ => exact verified_8 t
  | 7, _ => exact verified_9 t
  | 8, _ => exact verified_10 t
  | 9, _ => exact verified_11 t
  | 10, _ => exact verified_12 t
  | 11, _ => exact verified_13 t
  | 12, _ => exact verified_14 t
  | 13, _ => exact verified_15 t
  | 14, _ => exact verified_16 t
  | 15, _ => exact verified_17 t
  | 16, _ => exact verified_18 t
  | 17, _ => exact verified_19 t
  | 18, _ => exact verified_20 t
  | 19, _ => exact verified_21 t
  | 20, _ => exact verified_22 t
  | 21, _ => exact verified_23 t
  | 22, _ => exact verified_24 t
  | 23, _ => exact verified_25 t
  | 24, _ => exact verified_26 t
  | 25, _ => exact verified_27 t
  | 26, _ => exact verified_28 t
  | 27, _ => exact verified_29 t
  | 28, _ => exact verified_30 t
  | 29, _ => exact verified_31 t
  | 30, _ => exact verified_32 t
  | 31, _ => exact verified_33 t
  | 32, _ => exact verified_34 t
  | 33, _ => exact verified_35 t
  | 34, _ => exact verified_36 t
  | 35, _ => exact verified_37 t
  | 36, _ => exact verified_38 t
  | 37, _ => exact verified_39 t
  | 38, _ => exact verified_40 t
  | 39, _ => exact verified_41 t
  | 40, _ => exact verified_42 t
  | 41, _ => exact verified_43 t
  | 42, _ => exact verified_44 t
  | 43, _ => exact verified_45 t
  | 44, _ => exact verified_46 t
  | 45, _ => exact verified_47 t
  | v + 46, h => omega

#print axioms finite_cover
end SunA154258.QuartetConcrete.Q25Offset0
