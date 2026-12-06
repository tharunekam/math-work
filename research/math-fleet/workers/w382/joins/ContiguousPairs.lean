import ExactPopulation
import WindowBound90

namespace Erdos142Interval90.ContiguousPairs
open FourTermInterval Erdos142Interval90.ExactPopulation Erdos142Interval90.Orientation

/-- The first and last 45 physical sites of a free selection cannot have these exact sizes. -/
def Excluded (left right : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → count s 0 45 = left → count s 45 45 = right → False

theorem Excluded.swap {a b : Nat} (excluded : Excluded a b) : Excluded b a := by
  intro s free first last
  have front : count (reflect 90 s) 0 45 = count s 45 45 := count_reflect s 90 0 45 (by decide)
  have back : count (reflect 90 s) 45 45 = count s 0 45 := count_reflect s 90 45 45 (by decide)
  exact excluded _ (free_reflect free) (front.trans last) (back.trans first)

/-- Exact-size subsets suffice even when the original selection is larger. -/
theorem upper_of_exact {n k : Nat}
    (excluded : ∀ t : Nat → Bool, Free t n → count t 0 n = k+1 → False)
    {s : Nat → Bool} (free : Free s n) : count s 0 n ≤ k := by
  apply Nat.le_of_not_lt
  intro large
  obtain ⟨subfree, size⟩ := take_exact free (by omega : k+1 ≤ count s 0 n)
  exact excluded _ subfree size

def DensityLimit : Prop :=
  ∀ s : Nat → Bool, Free s 90 → 41 ≤ count s 0 90 → count s 0 45 ≤ 22 ∧ count s 45 45 ≤ 22

/-- The original 90-site upper bound reduces to two exact populations. -/
theorem upper40 (limits : DensityLimit) (p21 : Excluded 21 20) (p22 : Excluded 22 19)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 := by
  apply upper_of_exact (free := free)
  intro t ok total
  have bounds := limits t ok (by omega)
  have parts : count t 0 90 = count t 0 45 + count t 45 45 := count_append t 0 45 45
  have options : count t 0 45 = 19 ∨ count t 0 45 = 20 ∨ count t 0 45 = 21 ∨ count t 0 45 = 22 := by omega
  rcases options with h | h | h | h
  · exact p22.swap t ok h (by omega)
  · exact p21.swap t ok h (by omega)
  · exact p21 t ok h (by omega)
  · exact p22 t ok h (by omega)

/-- Excluding the two exact pairs of total size 42 gives the preceding bound of 41. -/
theorem upper41 (limits : DensityLimit) (p21 : Excluded 21 21) (p22 : Excluded 22 20)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 41 := by
  apply upper_of_exact (free := free)
  intro t ok total
  have bounds := limits t ok (by omega)
  have parts : count t 0 90 = count t 0 45 + count t 45 45 := count_append t 0 45 45
  have options : count t 0 45 = 20 ∨ count t 0 45 = 21 ∨ count t 0 45 = 22 := by omega
  rcases options with h | h | h
  · exact p22.swap t ok h (by omega)
  · exact p21 t ok h (by omega)
  · exact p22 t ok h (by omega)

end Erdos142Interval90.ContiguousPairs
