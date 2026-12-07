import Init

namespace Erdos132.FiveColourPacking

def digits (base : Int) : List Int → Int
  | [] => 0
  | a::as => a + base * digits base as

theorem zero_step {b a t : Int} (pos : 0 < b) (lo : -b < a) (hi : a < b)
    (h : a + b*t = 0) : a=0 ∧ t=0 := by
  have t0 : t=0 := by
    by_cases neg : t < 0
    · have below : t ≤ -1 := by omega
      have bound := Int.mul_le_mul_of_nonneg_left below (Int.le_of_lt pos)
      have upper : b*t ≤ -b := by simpa using bound
      omega
    · by_cases zero : t = 0
      · exact zero
      · have above : 1 ≤ t := by omega
        have bound := Int.mul_le_mul_of_nonneg_left above (Int.le_of_lt pos)
        have lower : b ≤ b*t := by simpa using bound
        omega
  exact ⟨by simpa [t0] using h,t0⟩

theorem all_zero_of_value_zero {b : Int} (pos : 0<b) (as : List Int)
    (bounds : ∀ a ∈ as, -b<a ∧ a<b) (h : digits b as=0) :
    ∀ a ∈ as, a=0 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    obtain ⟨a0,tail⟩ := zero_step pos (bounds a (.head _)).1 (bounds a (.head _)).2 h
    have rest := ih (fun x hx => bounds x (.tail _ hx)) tail
    intro x hx
    rcases List.mem_cons.mp hx with same | later
    · exact same.trans a0
    · exact rest x later

end Erdos132.FiveColourPacking
#print axioms Erdos132.FiveColourPacking.zero_step
#print axioms Erdos132.FiveColourPacking.all_zero_of_value_zero
