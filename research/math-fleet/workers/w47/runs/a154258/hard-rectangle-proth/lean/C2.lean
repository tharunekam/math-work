module
prelude
public import RectangleArithmetic

@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SunA154258.HardRectangle.C2
open SunA154258.HardRectangle

def n : Nat := 1305656648945982046554242877131855431754358386002221831039662692640011590208052505296007081434288421690270174134395449370933493791806108403284840922184957190539485415776559005882740955812839156837578542266267750096510208074651743114125976893051101274296992949776415644872324881884507613357085584512139727126020147122695646350688866578517239415713247851961259856364304233106401409419418298274027808100
def p : Nat := 1305656648945982046554242877131855431754358386002221831039662692640011590208052505296007081434288421690270174134395449370933493791806108403284840922184957190539485415776559005882740955812839156837578542266267750096510208074651743114125976893051101274296992949776415644872324881884507613357085584512139727126020147122695646350688866578517239415713247851961259856364304232455934104369471765828650139649
def z : Nat := 1301830190129132444500872471105546209461664079245558203962311952213089339087148993065724838461187519675043997953212783160718423918359209601413646540647414690270645420028666426783570467040626035507704032285435490802270035855247968663784843645512693474932529799514613680410128586046249387575137084117632899001294588126686438053812368550405773548750797468738693935128573383973242141604920044324774914971
theorem repeated_squaring : squares p z 667 = p-1 := by decide +kernel
theorem size_bound : p < (2^668+1)^2 := by decide +kernel
theorem prime_shape : 2 ≤ p ∧ p%2=1 := by decide +kernel
theorem winning_shift : n = p + (fastFib 3 + fastFib 73 * fastFib 73) := by decide +kernel

private def row_0 : List Nat := [2,3,2,2,3,2,2,3,2,2,29,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,7]
private theorem verified_0 (t : Fin 71) : ∃ d, covered n 2 (t.val+2) d = true := by
  have h : checkRow n 2 2 row_0 = true := by decide +kernel
  have len : row_0.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 2 row_0 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_1 : List Nat := [41,0,3,137,0,17,3,0,17,17,0,47,29,0,3,43,0,41,3,0,31,359,0,17,17,0,3,17,0,283,3,0,59,47,0,139,31,0,3,41,0,17,3,0,17,17,0,419,103,0,3,101,0,97,3,0,41,41,0,17,17,0,3,17,0,47,3,0,29,43,0]
private theorem verified_1 (t : Fin 71) : ∃ d, covered n 3 (t.val+2) d = true := by
  have h : checkRow n 3 2 row_1 = true := by decide +kernel
  have len : row_1.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 3 row_1 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_2 : List Nat := [2,73,2,2,11,2,2,23,2,2,73,2,2,23,2,2,13,2,2,71,2,2,11,2,2,83,2,2,313,2,2,23,2,2,11,2,2,23,2,2,89,2,2,89,2,2,307,2,2,173,2,2,11,2,2,23,2,2,13,2,2,23,2,2,11,2,2,167,2,2,67]
private theorem verified_2 (t : Fin 71) : ∃ d, covered n 4 (t.val+2) d = true := by
  have h : checkRow n 4 2 row_2 = true := by decide +kernel
  have len : row_2.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 4 row_2 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_3 : List Nat := [2,19,2,2,17,2,2,89,2,2,3,2,2,5,2,2,47,2,2,19,2,2,3,2,2,23,2,2,5,2,2,19,2,2,3,2,2,19,2,2,17,2,2,5,2,2,3,2,2,19,2,2,89,2,2,19,2,2,3,2,2,31,2,2,17,2,2,19,2,2,3]
private theorem verified_3 (t : Fin 71) : ∃ d, covered n 5 (t.val+2) d = true := by
  have h : checkRow n 5 2 row_3 = true := by decide +kernel
  have len : row_3.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 5 row_3 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_4 : List Nat := [19,0,3,251,0,11,3,0,233,13,0,11,89,0,3,11,0,19,3,0,23,11,0,13,23,0,3,31,0,13,3,0,19,19,0,11,19,0,3,307,0,11,3,0,23,11,0,23,23,0,3,11,0,19,3,0,31,13,0,31,31,0,3,67,0,11,3,0,19,19,0]
private theorem verified_4 (t : Fin 71) : ∃ d, covered n 6 (t.val+2) d = true := by
  have h : checkRow n 6 2 row_4 = true := by decide +kernel
  have len : row_4.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 6 row_4 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_5 : List Nat := [2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,37,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,41]
private theorem verified_5 (t : Fin 71) : ∃ d, covered n 7 (t.val+2) d = true := by
  have h : checkRow n 7 2 row_5 = true := by decide +kernel
  have len : row_5.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 7 row_5 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_6 : List Nat := [2,5,2,2,5,2,2,7,2,2,19,2,2,7,2,2,7,2,2,43,2,2,5,2,2,5,2,2,7,2,2,5,2,2,5,2,2,7,2,2,7,2,2,13,2,2,19,2,2,103,2,2,5,2,2,5,2,2,19,2,2,5,2,2,5,2,2,337,2,2,197]
private theorem verified_6 (t : Fin 71) : ∃ d, covered n 8 (t.val+2) d = true := by
  have h : checkRow n 8 2 row_6 = true := by decide +kernel
  have len : row_6.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 8 row_6 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_7 : List Nat := [3,0,7,3,0,3,5,0,3,3,0,3,3,0,17,3,0,3,7,0,3,3,0,3,3,0,5,3,0,3,5,0,3,3,0,3,3,0,11,3,0,3,7,0,3,3,0,3,3,0,5,3,0,3,17,0,3,3,0,3,3,0,103,3,0,3,5,0,3,3,0]
private theorem verified_7 (t : Fin 71) : ∃ d, covered n 9 (t.val+2) d = true := by
  have h : checkRow n 9 2 row_7 = true := by decide +kernel
  have len : row_7.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 9 row_7 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_8 : List Nat := [2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,11]
private theorem verified_8 (t : Fin 71) : ∃ d, covered n 10 (t.val+2) d = true := by
  have h : checkRow n 10 2 row_8 = true := by decide +kernel
  have len : row_8.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 10 row_8 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_9 : List Nat := [2,89,2,2,73,2,2,5,2,2,3,2,2,13,2,2,5,2,2,5,2,2,3,2,2,13,2,2,11,2,2,73,2,2,3,2,2,5,2,2,5,2,2,71,2,2,3,2,2,5,2,2,13,2,2,13,2,2,3,2,2,37,2,2,337,2,2,5,2,2,3]
private theorem verified_9 (t : Fin 71) : ∃ d, covered n 11 (t.val+2) d = true := by
  have h : checkRow n 11 2 row_9 = true := by decide +kernel
  have len : row_9.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 11 row_9 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_10 : List Nat := [5,0,73,7,0,19,5,0,11,5,0,7,41,0,317,97,0,5,11,0,5,127,0,19,41,0,5,5,0,5,5,0,41,7,0,7,5,0,11,5,0,7,83,0,41,19,0,5,11,0,5,7,0,347,101,0,5,5,0,5,5,0,257,19,0,7,5,0,11,5,0]
private theorem verified_10 (t : Fin 71) : ∃ d, covered n 12 (t.val+2) d = true := by
  have h : checkRow n 12 2 row_10 = true := by decide +kernel
  have len : row_10.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 12 row_10 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_11 : List Nat := [2,19,2,2,467,2,2,23,2,2,3,2,2,19,2,2,127,2,2,13,2,2,3,2,2,29,2,2,29,2,2,19,2,2,3,2,2,19,2,2,13,2,2,439,2,2,3,2,2,19,2,2,29,2,2,19,2,2,3,2,2,13,2,2,79,2,2,19,2,2,3]
private theorem verified_11 (t : Fin 71) : ∃ d, covered n 13 (t.val+2) d = true := by
  have h : checkRow n 13 2 row_11 = true := by decide +kernel
  have len : row_11.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 13 row_11 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_12 : List Nat := [2,31,2,2,11,2,2,13,2,2,3,2,2,263,2,2,67,2,2,293,2,2,3,2,2,31,2,2,107,2,2,13,2,2,3,2,2,223,2,2,107,2,2,373,2,2,3,2,2,13,2,2,11,2,2,31,2,2,3,2,2,31,2,2,11,2,2,59,2,2,3]
private theorem verified_12 (t : Fin 71) : ∃ d, covered n 14 (t.val+2) d = true := by
  have h : checkRow n 14 2 row_12 = true := by decide +kernel
  have len : row_12.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 14 row_12 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_13 : List Nat := [3,0,367,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,5,0,3,3,0,3,3,0,13,3,0,3,7,0,3,3,0,3,3,0,5,3,0,3,29,0,3,3,0,3,3,0,73,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,29,0,3,3,0]
private theorem verified_13 (t : Fin 71) : ∃ d, covered n 15 (t.val+2) d = true := by
  have h : checkRow n 15 2 row_13 = true := by decide +kernel
  have len : row_13.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 15 row_13 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_14 : List Nat := [2,11,2,2,7,2,2,7,2,2,29,2,2,7,2,2,7,2,2,13,2,2,349,2,2,11,2,2,7,2,2,7,2,2,17,2,2,7,2,2,7,2,2,17,2,2,457,2,2,43,2,2,7,2,2,7,2,2,41,2,2,7,2,2,7,2,2,29,2,2,17]
private theorem verified_14 (t : Fin 71) : ∃ d, covered n 16 (t.val+2) d = true := by
  have h : checkRow n 16 2 row_14 = true := by decide +kernel
  have len : row_14.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 16 row_14 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_15 : List Nat := [2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,271,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,383,2,2,3,2,2,3,2,2,3,2,2,7]
private theorem verified_15 (t : Fin 71) : ∃ d, covered n 17 (t.val+2) d = true := by
  have h : checkRow n 17 2 row_15 = true := by decide +kernel
  have len : row_15.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 17 row_15 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_16 : List Nat := [3,0,19,3,0,3,5,0,3,3,0,3,3,0,7,3,0,3,17,0,3,3,0,3,3,0,5,3,0,3,5,0,3,3,0,3,3,0,7,3,0,3,151,0,3,3,0,3,3,0,5,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,5,0,3,3,0]
private theorem verified_16 (t : Fin 71) : ∃ d, covered n 18 (t.val+2) d = true := by
  have h : checkRow n 18 2 row_16 = true := by decide +kernel
  have len : row_16.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 18 row_16 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_17 : List Nat := [2,5,2,2,5,2,2,431,2,2,3,2,2,59,2,2,109,2,2,79,2,2,3,2,2,5,2,2,11,2,2,5,2,2,3,2,2,13,2,2,97,2,2,13,2,2,3,2,2,349,2,2,5,2,2,5,2,2,3,2,2,5,2,2,5,2,2,113,2,2,3]
private theorem verified_17 (t : Fin 71) : ∃ d, covered n 19 (t.val+2) d = true := by
  have h : checkRow n 19 2 row_17 = true := by decide +kernel
  have len : row_17.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 19 row_17 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_18 : List Nat := [2,61,2,2,31,2,2,11,2,2,11,2,2,5,2,2,11,2,2,11,2,2,31,2,2,61,2,2,5,2,2,23,2,2,31,2,2,11,2,2,11,2,2,5,2,2,11,2,2,11,2,2,31,2,2,23,2,2,5,2,2,23,2,2,31,2,2,11,2,2,11]
private theorem verified_18 (t : Fin 71) : ∃ d, covered n 20 (t.val+2) d = true := by
  have h : checkRow n 20 2 row_18 = true := by decide +kernel
  have len : row_18.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 20 row_18 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_19 : List Nat := [179,0,3,13,0,5,3,0,11,83,0,5,5,0,3,5,0,13,3,0,13,5,0,43,5,0,3,199,0,131,3,0,5,359,0,5,109,0,3,269,0,5,3,0,5,5,0,149,11,0,3,5,0,383,3,0,43,199,0,13,13,0,3,13,0,5,3,0,11,409,0]
private theorem verified_19 (t : Fin 71) : ∃ d, covered n 21 (t.val+2) d = true := by
  have h : checkRow n 21 2 row_19 = true := by decide +kernel
  have len : row_19.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 21 row_19 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_20 : List Nat := [2,5,2,2,5,2,2,83,2,2,3,2,2,17,2,2,281,2,2,17,2,2,3,2,2,5,2,2,11,2,2,5,2,2,3,2,2,17,2,2,79,2,2,227,2,2,3,2,2,17,2,2,5,2,2,5,2,2,3,2,2,5,2,2,5,2,2,17,2,2,3]
private theorem verified_20 (t : Fin 71) : ∃ d, covered n 22 (t.val+2) d = true := by
  have h : checkRow n 22 2 row_20 = true := by decide +kernel
  have len : row_20.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 22 row_20 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_21 : List Nat := [2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,131,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,409,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,181]
private theorem verified_21 (t : Fin 71) : ∃ d, covered n 23 (t.val+2) d = true := by
  have h : checkRow n 23 2 row_21 = true := by decide +kernel
  have len : row_21.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 23 row_21 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_22 : List Nat := [7,0,11,239,0,7,53,0,7,23,0,23,7,0,11,7,0,19,19,0,7,7,0,7,7,0,23,199,0,7,17,0,7,19,0,19,7,0,17,7,0,97,11,0,7,7,0,7,7,0,19,19,0,7,11,0,7,23,0,23,7,0,11,7,0,53,17,0,7,7,0]
private theorem verified_22 (t : Fin 71) : ∃ d, covered n 24 (t.val+2) d = true := by
  have h : checkRow n 24 2 row_22 = true := by decide +kernel
  have len : row_22.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 24 row_22 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_23 : List Nat := [2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,61,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,137,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,167]
private theorem verified_23 (t : Fin 71) : ∃ d, covered n 25 (t.val+2) d = true := by
  have h : checkRow n 25 2 row_23 = true := by decide +kernel
  have len : row_23.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 25 row_23 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_24 : List Nat := [2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,79]
private theorem verified_24 (t : Fin 71) : ∃ d, covered n 26 (t.val+2) d = true := by
  have h : checkRow n 26 2 row_24 = true := by decide +kernel
  have len : row_24.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 26 row_24 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_25 : List Nat := [17,0,3,163,0,53,3,0,73,37,0,29,47,0,3,17,0,17,3,0,31,83,0,193,29,0,3,29,0,47,3,0,17,17,0,17,17,0,3,29,0,29,3,0,43,47,0,37,47,0,3,17,0,17,3,0,29,211,0,53,47,0,3,37,0,211,3,0,17,17,0]
private theorem verified_25 (t : Fin 71) : ∃ d, covered n 27 (t.val+2) d = true := by
  have h : checkRow n 27 2 row_25 = true := by decide +kernel
  have len : row_25.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 27 row_25 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_26 : List Nat := [2,5,2,2,5,2,2,13,2,2,47,2,2,53,2,2,73,2,2,7,2,2,5,2,2,5,2,2,271,2,2,5,2,2,5,2,2,53,2,2,293,2,2,7,2,2,13,2,2,7,2,2,5,2,2,5,2,2,47,2,2,5,2,2,5,2,2,7,2,2,281]
private theorem verified_26 (t : Fin 71) : ∃ d, covered n 28 (t.val+2) d = true := by
  have h : checkRow n 28 2 row_26 = true := by decide +kernel
  have len : row_26.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 28 row_26 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_27 : List Nat := [2,47,2,2,163,2,2,5,2,2,3,2,2,29,2,2,5,2,2,5,2,2,3,2,2,29,2,2,11,2,2,157,2,2,3,2,2,5,2,2,5,2,2,47,2,2,3,2,2,5,2,2,29,2,2,29,2,2,3,2,2,229,2,2,433,2,2,5,2,2,3]
private theorem verified_27 (t : Fin 71) : ∃ d, covered n 29 (t.val+2) d = true := by
  have h : checkRow n 29 2 row_27 = true := by decide +kernel
  have len : row_27.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 29 row_27 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_28 : List Nat := [11,0,3,5,0,19,3,0,5,11,0,29,17,0,3,59,0,11,3,0,11,181,0,5,29,0,3,11,0,11,3,0,31,5,0,389,11,0,3,11,0,19,3,0,53,19,0,11,5,0,3,101,0,5,3,0,11,11,0,11,11,0,3,5,0,53,3,0,5,11,0]
private theorem verified_28 (t : Fin 71) : ∃ d, covered n 30 (t.val+2) d = true := by
  have h : checkRow n 30 2 row_28 = true := by decide +kernel
  have len : row_28.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 30 row_28 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_29 : List Nat := [2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,37,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,5]
private theorem verified_29 (t : Fin 71) : ∃ d, covered n 31 (t.val+2) d = true := by
  have h : checkRow n 31 2 row_29 = true := by decide +kernel
  have len : row_29.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 31 row_29 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_30 : List Nat := [2,17,2,2,7,2,2,5,2,2,5,2,2,7,2,2,5,2,2,5,2,2,13,2,2,283,2,2,7,2,2,7,2,2,163,2,2,5,2,2,5,2,2,59,2,2,5,2,2,5,2,2,7,2,2,7,2,2,11,2,2,7,2,2,7,2,2,5,2,2,5]
private theorem verified_30 (t : Fin 71) : ∃ d, covered n 32 (t.val+2) d = true := by
  have h : checkRow n 32 2 row_30 = true := by decide +kernel
  have len : row_30.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 32 row_30 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_31 : List Nat := [3,0,71,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,151,0,3,3,0,3,3,0,17,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,17,0,3,3,0,3,3,0,31,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,31,0,3,3,0]
private theorem verified_31 (t : Fin 71) : ∃ d, covered n 33 (t.val+2) d = true := by
  have h : checkRow n 33 2 row_31 = true := by decide +kernel
  have len : row_31.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 33 row_31 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_32 : List Nat := [2,3,2,2,3,2,2,3,2,2,83,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,149,2,2,3,2,2,3,2,2,3,2,2,7]
private theorem verified_32 (t : Fin 71) : ∃ d, covered n 34 (t.val+2) d = true := by
  have h : checkRow n 34 2 row_32 = true := by decide +kernel
  have len : row_32.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 34 row_32 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_33 : List Nat := [2,31,2,2,13,2,2,13,2,2,3,2,2,5,2,2,17,2,2,179,2,2,3,2,2,17,2,2,5,2,2,13,2,2,3,2,2,23,2,2,167,2,2,5,2,2,3,2,2,13,2,2,17,2,2,23,2,2,3,2,2,17,2,2,61,2,2,317,2,2,3]
private theorem verified_33 (t : Fin 71) : ∃ d, covered n 35 (t.val+2) d = true := by
  have h : checkRow n 35 2 row_33 = true := by decide +kernel
  have len : row_33.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 35 row_33 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_34 : List Nat := [17,0,19,89,0,11,107,0,151,13,0,11,19,0,17,11,0,17,17,0,19,11,0,13,179,0,31,31,0,13,19,0,17,17,0,11,17,0,19,439,0,11,107,0,109,11,0,89,19,0,17,11,0,17,17,0,19,13,0,31,31,0,107,43,0,11,19,0,17,17,0]
private theorem verified_34 (t : Fin 71) : ∃ d, covered n 36 (t.val+2) d = true := by
  have h : checkRow n 36 2 row_34 = true := by decide +kernel
  have len : row_34.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 36 row_34 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_35 : List Nat := [2,13,2,2,191,2,2,17,2,2,3,2,2,47,2,2,17,2,2,41,2,2,3,2,2,17,2,2,47,2,2,47,2,2,3,2,2,13,2,2,41,2,2,13,2,2,3,2,2,89,2,2,17,2,2,83,2,2,3,2,2,17,2,2,47,2,2,311,2,2,3]
private theorem verified_35 (t : Fin 71) : ∃ d, covered n 37 (t.val+2) d = true := by
  have h : checkRow n 37 2 row_35 = true := by decide +kernel
  have len : row_35.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 37 row_35 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_36 : List Nat := [2,41,2,2,23,2,2,5,2,2,3,2,2,241,2,2,5,2,2,5,2,2,3,2,2,17,2,2,23,2,2,37,2,2,3,2,2,5,2,2,5,2,2,17,2,2,3,2,2,5,2,2,17,2,2,41,2,2,3,2,2,17,2,2,13,2,2,5,2,2,3]
private theorem verified_36 (t : Fin 71) : ∃ d, covered n 38 (t.val+2) d = true := by
  have h : checkRow n 38 2 row_36 = true := by decide +kernel
  have len : row_36.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 38 row_36 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_37 : List Nat := [3,0,5,3,0,3,17,0,3,3,0,3,3,0,5,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,79,0,3,3,0,3,3,0,11,3,0,3,5,0,3,3,0,3,3,0,7,3,0,3,5,0,3,3,0,3,3,0,5,3,0,3,7,0,3,3,0]
private theorem verified_37 (t : Fin 71) : ∃ d, covered n 39 (t.val+2) d = true := by
  have h : checkRow n 39 2 row_37 = true := by decide +kernel
  have len : row_37.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 39 row_37 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_38 : List Nat := [2,53,2,2,7,2,2,7,2,2,11,2,2,5,2,2,7,2,2,11,2,2,127,2,2,379,2,2,5,2,2,7,2,2,277,2,2,7,2,2,7,2,2,5,2,2,11,2,2,11,2,2,7,2,2,7,2,2,5,2,2,7,2,2,7,2,2,11,2,2,11]
private theorem verified_38 (t : Fin 71) : ∃ d, covered n 40 (t.val+2) d = true := by
  have h : checkRow n 40 2 row_38 = true := by decide +kernel
  have len : row_38.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 40 row_38 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_39 : List Nat := [2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,29]
private theorem verified_39 (t : Fin 71) : ∃ d, covered n 41 (t.val+2) d = true := by
  have h : checkRow n 41 2 row_39 = true := by decide +kernel
  have len : row_39.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 41 row_39 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_40 : List Nat := [3,0,5,3,0,3,13,0,3,3,0,3,3,0,5,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,313,0,3,3,0,3,3,0,11,3,0,3,5,0,3,3,0,3,3,0,7,3,0,3,5,0,3,3,0,3,3,0,5,3,0,3,7,0,3,3,0]
private theorem verified_40 (t : Fin 71) : ∃ d, covered n 42 (t.val+2) d = true := by
  have h : checkRow n 42 2 row_40 = true := by decide +kernel
  have len : row_40.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 42 row_40 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_41 : List Nat := [2,23,2,2,67,2,2,139,2,2,3,2,2,29,2,2,41,2,2,13,2,2,3,2,2,23,2,2,29,2,2,173,2,2,3,2,2,41,2,2,13,2,2,23,2,2,3,2,2,23,2,2,29,2,2,29,2,2,3,2,2,13,2,2,151,2,2,23,2,2,3]
private theorem verified_41 (t : Fin 71) : ∃ d, covered n 43 (t.val+2) d = true := by
  have h : checkRow n 43 2 row_41 = true := by decide +kernel
  have len : row_41.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 43 row_41 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_42 : List Nat := [2,7,2,2,11,2,2,43,2,2,19,2,2,29,2,2,131,2,2,7,2,2,11,2,2,7,2,2,19,2,2,31,2,2,11,2,2,241,2,2,13,2,2,7,2,2,19,2,2,7,2,2,11,2,2,29,2,2,19,2,2,13,2,2,11,2,2,7,2,2,29]
private theorem verified_42 (t : Fin 71) : ∃ d, covered n 44 (t.val+2) d = true := by
  have h : checkRow n 44 2 row_42 = true := by decide +kernel
  have len : row_42.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 44 row_42 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_43 : List Nat := [13,0,3,5,0,71,3,0,5,251,0,13,29,0,3,17,0,17,3,0,67,53,0,5,13,0,3,13,0,53,3,0,17,5,0,17,17,0,3,13,0,13,3,0,67,127,0,101,5,0,3,17,0,5,3,0,13,157,0,233,103,0,3,5,0,109,3,0,5,13,0]
private theorem verified_43 (t : Fin 71) : ∃ d, covered n 45 (t.val+2) d = true := by
  have h : checkRow n 45 2 row_43 = true := by decide +kernel
  have len : row_43.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 45 row_43 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_44 : List Nat := [2,11,2,2,59,2,2,37,2,2,3,2,2,199,2,2,73,2,2,53,2,2,3,2,2,11,2,2,71,2,2,11,2,2,3,2,2,59,2,2,37,2,2,229,2,2,3,2,2,199,2,2,101,2,2,11,2,2,3,2,2,11,2,2,103,2,2,229,2,2,3]
private theorem verified_44 (t : Fin 71) : ∃ d, covered n 46 (t.val+2) d = true := by
  have h : checkRow n 46 2 row_44 = true := by decide +kernel
  have len : row_44.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 46 row_44 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_45 : List Nat := [2,3,2,2,3,2,2,3,2,2,41,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,389,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,197,2,2,3,2,2,3,2,2,3,2,2,7]
private theorem verified_45 (t : Fin 71) : ∃ d, covered n 47 (t.val+2) d = true := by
  have h : checkRow n 47 2 row_45 = true := by decide +kernel
  have len : row_45.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 47 row_45 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_46 : List Nat := [7,0,5,277,0,5,79,0,7,19,0,5,5,0,5,5,0,257,23,0,7,5,0,7,5,0,23,19,0,7,397,0,5,23,0,5,7,0,157,7,0,5,5,0,5,5,0,7,7,0,23,5,0,7,5,0,7,23,0,19,7,0,5,7,0,5,23,0,7,7,0]
private theorem verified_46 (t : Fin 71) : ∃ d, covered n 48 (t.val+2) d = true := by
  have h : checkRow n 48 2 row_46 = true := by decide +kernel
  have len : row_46.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 48 row_46 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_47 : List Nat := [2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,5]
private theorem verified_47 (t : Fin 71) : ∃ d, covered n 49 (t.val+2) d = true := by
  have h : checkRow n 49 2 row_47 = true := by decide +kernel
  have len : row_47.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 49 row_47 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_48 : List Nat := [2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,31,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7]
private theorem verified_48 (t : Fin 71) : ∃ d, covered n 50 (t.val+2) d = true := by
  have h : checkRow n 50 2 row_48 = true := by decide +kernel
  have len : row_48.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 50 row_48 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_49 : List Nat := [5,0,3,59,0,89,3,0,11,5,0,151,461,0,3,37,0,5,3,0,5,197,0,61,241,0,3,5,0,5,3,0,191,61,0,83,5,0,3,5,0,431,3,0,181,83,0,5,11,0,3,59,0,37,3,0,5,5,0,5,5,0,3,61,0,67,3,0,11,5,0]
private theorem verified_49 (t : Fin 71) : ∃ d, covered n 51 (t.val+2) d = true := by
  have h : checkRow n 51 2 row_49 = true := by decide +kernel
  have len : row_49.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 51 row_49 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_50 : List Nat := [2,79,2,2,41,2,2,5,2,2,5,2,2,23,2,2,5,2,2,5,2,2,241,2,2,17,2,2,11,2,2,23,2,2,17,2,2,5,2,2,5,2,2,17,2,2,5,2,2,5,2,2,17,2,2,23,2,2,11,2,2,17,2,2,41,2,2,5,2,2,5]
private theorem verified_50 (t : Fin 71) : ∃ d, covered n 52 (t.val+2) d = true := by
  have h : checkRow n 52 2 row_50 = true := by decide +kernel
  have len : row_50.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 52 row_50 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_51 : List Nat := [2,23,2,2,53,2,2,149,2,2,3,2,2,109,2,2,137,2,2,23,2,2,3,2,2,23,2,2,101,2,2,379,2,2,3,2,2,109,2,2,29,2,2,23,2,2,3,2,2,23,2,2,331,2,2,227,2,2,3,2,2,443,2,2,73,2,2,23,2,2,3]
private theorem verified_51 (t : Fin 71) : ∃ d, covered n 53 (t.val+2) d = true := by
  have h : checkRow n 53 2 row_51 = true := by decide +kernel
  have len : row_51.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 53 row_51 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_52 : List Nat := [17,0,3,139,0,13,3,0,107,367,0,191,11,0,3,17,0,17,3,0,19,23,0,23,11,0,3,113,0,67,3,0,11,13,0,17,17,0,3,139,0,271,3,0,11,23,0,13,19,0,3,17,0,17,3,0,19,269,0,53,107,0,3,293,0,113,3,0,13,17,0]
private theorem verified_52 (t : Fin 71) : ∃ d, covered n 54 (t.val+2) d = true := by
  have h : checkRow n 54 2 row_52 = true := by decide +kernel
  have len : row_52.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 54 row_52 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_53 : List Nat := [2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,59,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,53,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,29]
private theorem verified_53 (t : Fin 71) : ∃ d, covered n 55 (t.val+2) d = true := by
  have h : checkRow n 55 2 row_53 = true := by decide +kernel
  have len : row_53.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 55 row_53 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_54 : List Nat := [2,11,2,2,7,2,2,7,2,2,43,2,2,7,2,2,7,2,2,149,2,2,233,2,2,11,2,2,7,2,2,7,2,2,13,2,2,7,2,2,7,2,2,79,2,2,13,2,2,13,2,2,7,2,2,7,2,2,41,2,2,7,2,2,7,2,2,109,2,2,281]
private theorem verified_54 (t : Fin 71) : ∃ d, covered n 56 (t.val+2) d = true := by
  have h : checkRow n 56 2 row_54 = true := by decide +kernel
  have len : row_54.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 56 row_54 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_55 : List Nat := [3,0,7,3,0,3,31,0,3,3,0,3,3,0,29,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,97,0,3,3,0,3,3,0,29,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,331,0,3,3,0,3,3,0,233,3,0,3,7,0,3,3,0]
private theorem verified_55 (t : Fin 71) : ∃ d, covered n 57 (t.val+2) d = true := by
  have h : checkRow n 57 2 row_55 = true := by decide +kernel
  have len : row_55.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 57 row_55 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_56 : List Nat := [2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,23,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,5]
private theorem verified_56 (t : Fin 71) : ∃ d, covered n 58 (t.val+2) d = true := by
  have h : checkRow n 58 2 row_56 = true := by decide +kernel
  have len : row_56.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 58 row_56 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_57 : List Nat := [2,5,2,2,5,2,2,61,2,2,3,2,2,19,2,2,47,2,2,19,2,2,3,2,2,5,2,2,11,2,2,5,2,2,3,2,2,19,2,2,29,2,2,71,2,2,3,2,2,19,2,2,5,2,2,5,2,2,3,2,2,5,2,2,5,2,2,19,2,2,3]
private theorem verified_57 (t : Fin 71) : ∃ d, covered n 59 (t.val+2) d = true := by
  have h : checkRow n 59 2 row_57 = true := by decide +kernel
  have len : row_57.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 59 row_57 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_58 : List Nat := [11,0,13,5,0,79,11,0,5,7,0,7,17,0,19,19,0,7,5,0,11,131,0,5,31,0,11,7,0,11,11,0,19,5,0,7,11,0,5,11,0,7,47,0,13,113,0,11,5,0,11,7,0,5,19,0,11,7,0,7,11,0,31,5,0,7,11,0,5,11,0]
private theorem verified_58 (t : Fin 71) : ∃ d, covered n 60 (t.val+2) d = true := by
  have h : checkRow n 60 2 row_58 = true := by decide +kernel
  have len : row_58.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 60 row_58 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_59 : List Nat := [2,5,2,2,5,2,2,23,2,2,3,2,2,23,2,2,89,2,2,61,2,2,3,2,2,5,2,2,11,2,2,5,2,2,3,2,2,23,2,2,43,2,2,43,2,2,3,2,2,47,2,2,5,2,2,5,2,2,3,2,2,5,2,2,5,2,2,61,2,2,3]
private theorem verified_59 (t : Fin 71) : ∃ d, covered n 61 (t.val+2) d = true := by
  have h : checkRow n 61 2 row_59 = true := by decide +kernel
  have len : row_59.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 61 row_59 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_60 : List Nat := [2,5,2,2,5,2,2,59,2,2,3,2,2,353,2,2,281,2,2,61,2,2,3,2,2,5,2,2,11,2,2,5,2,2,3,2,2,13,2,2,19,2,2,13,2,2,3,2,2,61,2,2,5,2,2,5,2,2,3,2,2,5,2,2,5,2,2,61,2,2,3]
private theorem verified_60 (t : Fin 71) : ∃ d, covered n 62 (t.val+2) d = true := by
  have h : checkRow n 62 2 row_60 = true := by decide +kernel
  have len : row_60.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 62 row_60 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_61 : List Nat := [3,0,401,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,13,0,3,3,0,3,3,0,83,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,421,0,3,3,0,3,3,0,17,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,31,0,3,3,0]
private theorem verified_61 (t : Fin 71) : ∃ d, covered n 63 (t.val+2) d = true := by
  have h : checkRow n 63 2 row_61 = true := by decide +kernel
  have len : row_61.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 63 row_61 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_62 : List Nat := [2,13,2,2,7,2,2,7,2,2,173,2,2,7,2,2,7,2,2,463,2,2,11,2,2,449,2,2,7,2,2,7,2,2,11,2,2,7,2,2,7,2,2,13,2,2,43,2,2,353,2,2,7,2,2,7,2,2,157,2,2,7,2,2,7,2,2,37,2,2,67]
private theorem verified_62 (t : Fin 71) : ∃ d, covered n 64 (t.val+2) d = true := by
  have h : checkRow n 64 2 row_62 = true := by decide +kernel
  have len : row_62.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 64 row_62 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_63 : List Nat := [2,3,2,2,3,2,2,3,2,2,79,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,107,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7]
private theorem verified_63 (t : Fin 71) : ∃ d, covered n 65 (t.val+2) d = true := by
  have h : checkRow n 65 2 row_63 = true := by decide +kernel
  have len : row_63.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 65 row_63 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_64 : List Nat := [3,0,13,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,137,0,3,3,0,3,3,0,31,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,337,0,3,3,0,3,3,0,13,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,17,0,3,3,0]
private theorem verified_64 (t : Fin 71) : ∃ d, covered n 66 (t.val+2) d = true := by
  have h : checkRow n 66 2 row_64 = true := by decide +kernel
  have len : row_64.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 66 row_64 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_65 : List Nat := [2,19,2,2,17,2,2,239,2,2,3,2,2,13,2,2,71,2,2,19,2,2,3,2,2,13,2,2,13,2,2,19,2,2,3,2,2,19,2,2,17,2,2,47,2,2,3,2,2,19,2,2,13,2,2,13,2,2,3,2,2,43,2,2,17,2,2,13,2,2,3]
private theorem verified_65 (t : Fin 71) : ∃ d, covered n 67 (t.val+2) d = true := by
  have h : checkRow n 67 2 row_65 = true := by decide +kernel
  have len : row_65.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 67 row_65 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_66 : List Nat := [2,5,2,2,5,2,2,23,2,2,131,2,2,17,2,2,97,2,2,17,2,2,5,2,2,5,2,2,227,2,2,5,2,2,5,2,2,17,2,2,37,2,2,193,2,2,43,2,2,17,2,2,5,2,2,5,2,2,211,2,2,5,2,2,5,2,2,17,2,2,37]
private theorem verified_66 (t : Fin 71) : ∃ d, covered n 68 (t.val+2) d = true := by
  have h : checkRow n 68 2 row_66 = true := by decide +kernel
  have len : row_66.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 68 row_66 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_67 : List Nat := [5,0,3,61,0,13,3,0,11,5,0,29,13,0,3,47,0,5,3,0,5,311,0,17,17,0,3,5,0,5,3,0,47,13,0,163,5,0,3,5,0,17,3,0,17,17,0,5,11,0,3,269,0,29,3,0,5,5,0,5,5,0,3,17,0,71,3,0,11,5,0]
private theorem verified_67 (t : Fin 71) : ∃ d, covered n 69 (t.val+2) d = true := by
  have h : checkRow n 69 2 row_67 = true := by decide +kernel
  have len : row_67.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 69 row_67 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_68 : List Nat := [2,61,2,2,13,2,2,11,2,2,3,2,2,5,2,2,11,2,2,11,2,2,3,2,2,61,2,2,5,2,2,13,2,2,3,2,2,11,2,2,11,2,2,5,2,2,3,2,2,11,2,2,37,2,2,61,2,2,3,2,2,53,2,2,193,2,2,11,2,2,3]
private theorem verified_68 (t : Fin 71) : ∃ d, covered n 70 (t.val+2) d = true := by
  have h : checkRow n 70 2 row_68 = true := by decide +kernel
  have len : row_68.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 70 row_68 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_69 : List Nat := [2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,263,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,5]
private theorem verified_69 (t : Fin 71) : ∃ d, covered n 71 (t.val+2) d = true := by
  have h : checkRow n 71 2 row_69 = true := by decide +kernel
  have len : row_69.length = 71 := by decide +kernel
  obtain ⟨d,hd⟩ := row_sound n 71 row_69 2 t.val h (len.symm ▸ t.isLt)
  exact ⟨d,by simpa only [Nat.add_comm 2 t.val] using hd⟩

private def row_70 : List Nat := [5,0,19,223,0,7,5,0,7,5,0,23,7,0,17,7,0,5,11,0,5,7,0,7,7,0,5,5,0,5,5,0,7,13,0,17,5,0,11,5,0,29,23,0,7,7,0,5,7,0,5,17,0,7,13,0,5,5,0,5,5,0,107,7,0,71,5,0,7,5,0]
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
end SunA154258.HardRectangle.C2
