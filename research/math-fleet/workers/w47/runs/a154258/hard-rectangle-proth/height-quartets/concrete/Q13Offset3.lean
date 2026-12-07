module
prelude
public import Q13Prime
@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SunA154258.QuartetConcrete.Q13Offset3
open SunA154258.HardRectangle

def n : Nat := 532304224510049532433112650259861472904480756993436007146883034435590766124332631575452786102369344976057584811299861
theorem winning_shift : n = SunA154258.QuartetConcrete.Q13Prime.p + (fastFib 4 + fastFib 13 * fastFib 13) := by decide +kernel

private def row_2 : List Nat := [3,2,89,3,2,3,107,2,3,3,2]
private theorem verified_2 (t : Fin 11) : ∃ d, covered n 2 (t.val+2) d = true := by
  have h : checkRow n 2 2 row_2 = true := by decide +kernel
  have len : row_2.length = 11 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 2 row_2 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_3 : List Nat := [2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_3 (t : Fin 11) : ∃ d, covered n 3 (t.val+2) d = true := by
  have h : checkRow n 3 2 row_3 = true := by decide +kernel
  have len : row_3.length = 11 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 3 row_3 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_4 : List Nat := [61,2,13,97,2,17,17,2,13,17,2]
private theorem verified_4 (t : Fin 11) : ∃ d, covered n 4 (t.val+2) d = true := by
  have h : checkRow n 4 2 row_4 = true := by decide +kernel
  have len : row_4.length = 11 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 4 row_4 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_5 : List Nat := [5,2,3,7,2,31,3,2,11,5,2]
private theorem verified_5 (t : Fin 11) : ∃ d, covered n 5 (t.val+2) d = true := by
  have h : checkRow n 5 2 row_5 = true := by decide +kernel
  have len : row_5.length = 11 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 5 row_5 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_6 : List Nat := [2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_6 (t : Fin 11) : ∃ d, covered n 6 (t.val+2) d = true := by
  have h : checkRow n 6 2 row_6 = true := by decide +kernel
  have len : row_6.length = 11 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 6 row_6 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_7 : List Nat := [3,2,113,3,2,3,13,2,3,3,2]
private theorem verified_7 (t : Fin 11) : ∃ d, covered n 7 (t.val+2) d = true := by
  have h : checkRow n 7 2 row_7 = true := by decide +kernel
  have len : row_7.length = 11 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 7 row_7 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_8 : List Nat := [113,2,7,5,2,43,71,2,5,13,2]
private theorem verified_8 (t : Fin 11) : ∃ d, covered n 8 (t.val+2) d = true := by
  have h : checkRow n 8 2 row_8 = true := by decide +kernel
  have len : row_8.length = 11 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 8 row_8 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_9 : List Nat := [2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_9 (t : Fin 11) : ∃ d, covered n 9 (t.val+2) d = true := by
  have h : checkRow n 9 2 row_9 = true := by decide +kernel
  have len : row_9.length = 11 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 9 row_9 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_10 : List Nat := [3,2,13,3,2,3,5,2,3,3,2]
private theorem verified_10 (t : Fin 11) : ∃ d, covered n 10 (t.val+2) d = true := by
  have h : checkRow n 10 2 row_10 = true := by decide +kernel
  have len : row_10.length = 11 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 10 row_10 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_11 : List Nat := [13,2,3,7,2,11,3,2,43,7,2]
private theorem verified_11 (t : Fin 11) : ∃ d, covered n 11 (t.val+2) d = true := by
  have h : checkRow n 11 2 row_11 = true := by decide +kernel
  have len : row_11.length = 11 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 11 row_11 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_12 : List Nat := [2,0,2,2,0,2,2,0,2,2,0]
private theorem verified_12 (t : Fin 11) : ∃ d, covered n 12 (t.val+2) d = true := by
  have h : checkRow n 12 2 row_12 = true := by decide +kernel
  have len : row_12.length = 11 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 12 row_12 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

theorem finite_cover (s t : Fin 11) : ∃ d, covered n (s.val+2) (t.val+2) d = true := by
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
  | v + 11, h => omega

#print axioms finite_cover
end SunA154258.QuartetConcrete.Q13Offset3
