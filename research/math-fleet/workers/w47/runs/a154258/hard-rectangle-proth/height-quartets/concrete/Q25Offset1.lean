module
prelude
public import Q25Prime
@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SunA154258.QuartetConcrete.Q25Offset1
open SunA154258.HardRectangle

def n : Nat := 40507918823832808374430368337365996535367977490079472811021794190493554376184054272164947009751126546075175755574387486236361926062649509572031417758653841294837554529447549360182490131073724719656613413344953141951391851028396276158306106570781161669339883623392941337806534424906012635255663779564491683970140967246580892788317618447665648193821740917802292796750770963331650616413138413787526407740891115146952305443
theorem winning_shift : n = SunA154258.QuartetConcrete.Q25Prime.p + (fastFib 2 + fastFib 25 * fastFib 25) := by decide +kernel

private def row_2 : List Nat := [17,2,11,229,2,113,197,2,13,61,2,107,11,2,11,17,2,17,17,2,37,41,2]
private theorem verified_2 (t : Fin 23) : ∃ d, covered n 2 (t.val+2) d = true := by
  have h : checkRow n 2 2 row_2 = true := by decide +kernel
  have len : row_2.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 2 row_2 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_3 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_3 (t : Fin 23) : ∃ d, covered n 3 (t.val+2) d = true := by
  have h : checkRow n 3 2 row_3 = true := by decide +kernel
  have len : row_3.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 3 row_3 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_4 : List Nat := [7,2,3,5,2,7,3,2,5,17,2,163,7,2,3,7,2,347,3,2,7,7,2]
private theorem verified_4 (t : Fin 23) : ∃ d, covered n 4 (t.val+2) d = true := by
  have h : checkRow n 4 2 row_4 = true := by decide +kernel
  have len : row_4.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 4 row_4 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_5 : List Nat := [3,2,79,3,2,3,47,2,3,3,2,3,3,2,19,3,2,3,19,2,3,3,2]
private theorem verified_5 (t : Fin 23) : ∃ d, covered n 5 (t.val+2) d = true := by
  have h : checkRow n 5 2 row_5 = true := by decide +kernel
  have len : row_5.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 5 row_5 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_6 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_6 (t : Fin 23) : ∃ d, covered n 6 (t.val+2) d = true := by
  have h : checkRow n 6 2 row_6 = true := by decide +kernel
  have len : row_6.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 6 row_6 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_7 : List Nat := [79,2,457,5,2,37,59,2,5,373,2,103,223,2,257,83,2,383,5,2,127,109,2]
private theorem verified_7 (t : Fin 23) : ∃ d, covered n 7 (t.val+2) d = true := by
  have h : checkRow n 7 2 row_7 = true := by decide +kernel
  have len : row_7.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 7 row_7 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_8 : List Nat := [457,2,3,7,2,31,3,2,11,7,2,7,271,2,3,359,2,7,3,2,277,31,2]
private theorem verified_8 (t : Fin 23) : ∃ d, covered n 8 (t.val+2) d = true := by
  have h : checkRow n 8 2 row_8 = true := by decide +kernel
  have len : row_8.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 8 row_8 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_9 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_9 (t : Fin 23) : ∃ d, covered n 9 (t.val+2) d = true := by
  have h : checkRow n 9 2 row_9 = true := by decide +kernel
  have len : row_9.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 9 row_9 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_10 : List Nat := [71,2,29,251,2,73,83,2,29,409,2,449,283,2,151,211,2,101,349,2,67,197,2]
private theorem verified_10 (t : Fin 23) : ∃ d, covered n 10 (t.val+2) d = true := by
  have h : checkRow n 10 2 row_10 = true := by decide +kernel
  have len : row_10.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 10 row_10 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_11 : List Nat := [3,2,5,3,2,3,13,2,3,3,2,3,3,2,5,3,2,3,13,2,3,3,2]
private theorem verified_11 (t : Fin 23) : ∃ d, covered n 11 (t.val+2) d = true := by
  have h : checkRow n 11 2 row_11 = true := by decide +kernel
  have len : row_11.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 11 row_11 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_12 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_12 (t : Fin 23) : ∃ d, covered n 12 (t.val+2) d = true := by
  have h : checkRow n 12 2 row_12 = true := by decide +kernel
  have len : row_12.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 12 row_12 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_13 : List Nat := [3,2,7,3,2,3,97,2,3,3,2,3,3,2,19,3,2,3,5,2,3,3,2]
private theorem verified_13 (t : Fin 23) : ∃ d, covered n 13 (t.val+2) d = true := by
  have h : checkRow n 13 2 row_13 = true := by decide +kernel
  have len : row_13.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 13 row_13 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_14 : List Nat := [3,2,19,3,2,3,5,2,3,3,2,3,3,2,127,3,2,3,29,2,3,3,2]
private theorem verified_14 (t : Fin 23) : ∃ d, covered n 14 (t.val+2) d = true := by
  have h : checkRow n 14 2 row_14 = true := by decide +kernel
  have len : row_14.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 14 row_14 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_15 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_15 (t : Fin 23) : ∃ d, covered n 15 (t.val+2) d = true := by
  have h : checkRow n 15 2 row_15 = true := by decide +kernel
  have len : row_15.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 15 row_15 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_16 : List Nat := [5,2,3,7,2,89,3,2,113,5,2,7,53,2,3,17,2,5,3,2,5,137,2]
private theorem verified_16 (t : Fin 23) : ∃ d, covered n 16 (t.val+2) d = true := by
  have h : checkRow n 16 2 row_16 = true := by decide +kernel
  have len : row_16.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 16 row_16 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_17 : List Nat := [5,2,53,13,2,173,5,2,37,5,2,181,43,2,263,29,2,5,13,2,5,13,2]
private theorem verified_17 (t : Fin 23) : ∃ d, covered n 17 (t.val+2) d = true := by
  have h : checkRow n 17 2 row_17 = true := by decide +kernel
  have len : row_17.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 17 row_17 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_18 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_18 (t : Fin 23) : ∃ d, covered n 18 (t.val+2) d = true := by
  have h : checkRow n 18 2 row_18 = true := by decide +kernel
  have len : row_18.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 18 row_18 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_19 : List Nat := [3,2,7,3,2,3,37,2,3,3,2,3,3,2,11,3,2,3,7,2,3,3,2]
private theorem verified_19 (t : Fin 23) : ∃ d, covered n 19 (t.val+2) d = true := by
  have h : checkRow n 19 2 row_19 = true := by decide +kernel
  have len : row_19.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 19 row_19 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_20 : List Nat := [7,2,3,439,2,7,3,2,7,37,2,41,7,2,3,7,2,199,3,2,7,7,2]
private theorem verified_20 (t : Fin 23) : ∃ d, covered n 20 (t.val+2) d = true := by
  have h : checkRow n 20 2 row_20 = true := by decide +kernel
  have len : row_20.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 20 row_20 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_21 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_21 (t : Fin 23) : ∃ d, covered n 21 (t.val+2) d = true := by
  have h : checkRow n 21 2 row_21 = true := by decide +kernel
  have len : row_21.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 21 row_21 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_22 : List Nat := [3,2,11,3,2,3,251,2,3,3,2,3,3,2,11,3,2,3,461,2,3,3,2]
private theorem verified_22 (t : Fin 23) : ∃ d, covered n 22 (t.val+2) d = true := by
  have h : checkRow n 22 2 row_22 = true := by decide +kernel
  have len : row_22.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 22 row_22 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_23 : List Nat := [5,2,167,269,2,137,5,2,151,5,2,29,179,2,19,19,2,5,19,2,5,127,2]
private theorem verified_23 (t : Fin 23) : ∃ d, covered n 23 (t.val+2) d = true := by
  have h : checkRow n 23 2 row_23 = true := by decide +kernel
  have len : row_23.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 23 row_23 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_24 : List Nat := [2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_24 (t : Fin 23) : ∃ d, covered n 24 (t.val+2) d = true := by
  have h : checkRow n 24 2 row_24 = true := by decide +kernel
  have len : row_24.length = 23 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 24 row_24 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

theorem finite_cover (s t : Fin 23) : ∃ d, covered n (s.val+2) (t.val+2) d = true := by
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
  | v + 23, h => omega

#print axioms finite_cover
end SunA154258.QuartetConcrete.Q25Offset1
