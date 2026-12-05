import WordReach
import VerifiedRankWindow

namespace FourTermInterval.DensitySweep.Word

open Rank15

private theorem coversRight : covers.all (fun cs => cs.all (fun c => decide (45 ≤ c.start))) = true :=
  by decide +kernel

private theorem extract_congr {f g : Nat → Bool} {a d w : Nat}
    (h : ∀ i, i < w → f (a+i*d) = g (a+i*d)) : extract f a d w = extract g a d w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · rw [extract_bit _ _ _ _ _ hi, extract_bit _ _ _ _ _ hi, h i hi]
  · have le : 2^w ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (extract_lt f a d w) le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (extract_lt g a d w) le)]

/-- Every attainable completion count survives the word-based capacity tests.
The mask uses the absolute bit positions 45 through 89 of the suffix. -/
theorem canReach_sound (avail need : Nat) {s : Nat → Bool} (hf : Free s 90)
    (xs : List Nat) (nd : xs.Nodup)
    (inside : ∀ i ∈ xs, 45 ≤ i ∧ i < 90 ∧ avail.testBit i = true)
    (enoughSelected : need ≤ xs.countP s) : canReach avail need = true := by
  let ys := (List.range' 45 45).filter avail.testBit
  have ynd : ys.Nodup := (List.filter_sublist).nodup (List.nodup_range' 1)
  have ydom : ∀ i ∈ ys, 45 ≤ i ∧ i < 90 := by
    intro i hi
    exact List.mem_range'_1.mp (List.mem_filter.mp hi).1
  have ymem (x : Nat) (hlo : 45 ≤ x) (hhi : x < 90) : ys.contains x = avail.testBit x := by
    rw [Bool.eq_iff_iff]
    have hr : x ∈ List.range' 45 45 := List.mem_range'_1.mpr ⟨hlo,hhi⟩
    simp [ys, hr]
  have added : xs.countP s ≤ ys.countP s := by
    simp only [List.countP_eq_length_filter]
    apply (List.filter_sublist.nodup nd).length_le_of_subset
    intro x hx
    have h := List.mem_filter.mp hx
    have xp := inside x h.1
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨xp.1,xp.2.1⟩,xp.2.2⟩,h.2⟩
  apply List.all_eq_true.mpr
  intro cs hcs
  have valid := List.all_eq_true.mp coversValid cs hcs
  have right := List.all_eq_true.mp coversRight cs hcs
  have geom : cs.all Chunk.soundGeometry = true := by
    simp only [validCover, Bool.and_eq_true] at valid
    exact valid.1
  have bound := coverBound_sound (@Rank15.affine_upper (n := 90)) hf ys ynd ydom cs valid
  have eq : coverBound ys cs = (capacities avail cs).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    have ok := List.all_eq_true.mp geom c hc
    simp only [Chunk.soundGeometry, decide_eq_true_eq] at ok
    have lo := of_decide_eq_true (List.all_eq_true.mp right c hc)
    rw [Rank15.Word.wordExtract_eq]
    apply congrArg rank
    apply extract_congr
    intro i hi
    have hmul := Nat.mul_le_mul_right c.step (show i ≤ c.width-1 by omega)
    exact ymem _ (by omega) (by omega)
  apply enough_of_le
  rw [← eq]
  exact Nat.le_trans enoughSelected (Nat.le_trans added bound)

#print axioms canReach_sound
end FourTermInterval.DensitySweep.Word
