import Init.Omega

namespace PrimeCutoffFibers

/-- The denominator for level index i is 2(i+1). -/
def width (i : Nat) : Nat := 2 * (i + 1)

/-- Adjacent level blocks start at 0, 2, 6, 12, ... . -/
def start (i : Nat) : Nat := i * (i + 1)

def code (i y : Nat) : Nat := start i + y % width i

theorem next_start (i : Nat) : start i + width i = start (i + 1) := by
  unfold start width
  calc
    i * (i + 1) + 2 * (i + 1) = (i + 2) * (i + 1) := (Nat.add_mul _ _ _).symm
    _ = (i + 1) * (i + 1 + 1) := Nat.mul_comm _ _

theorem code_interval (i y : Nat) : start i ≤ code i y ∧ code i y < start (i + 1) := by
  have hp : 0 < width i := by unfold width; omega
  have hm := Nat.mod_lt y hp
  have hn := next_start i
  unfold code
  omega

theorem start_mono {i j : Nat} (h : i ≤ j) : start i ≤ start j :=
  Nat.mul_le_mul h (by omega)

theorem strictly_separated {i j : Nat} (h : i < j) (y z : Nat) : code i y < code j z :=
  Nat.lt_of_lt_of_le (code_interval i y).2
    (Nat.le_trans (start_mono (show i + 1 ≤ j by omega)) (code_interval j z).1)

/-- Within a quotient fiber the block code recovers both the level and length. -/
theorem quotient_code_injective {i j y z : Nat}
    (qn : y / width i = z / width j) (same : code i y = code j z) :
    i = j ∧ y = z := by
  have ij : i = j := by
    by_cases a : i < j
    · have := strictly_separated a y z
      omega
    · by_cases b : j < i
      · have := strictly_separated b z y
        omega
      · omega
  subst j
  refine ⟨rfl, ?_⟩
  have remainder : y % width i = z % width i := by
    unfold code at same
    omega
  calc
    y = y % width i + width i * (y / width i) := (Nat.mod_add_div y (width i)).symm
    _ = z % width i + width i * (z / width i) := by rw [remainder, qn]
    _ = z := Nat.mod_add_div z (width i)

/-- A quotient shared by many distinct input records has an injective code
    below K(K+1) whenever their one-based levels do not exceed K. -/
theorem fiber_code_bound {α : Type} {length : α → Nat}
    (injective : ∀ a b, length a = length b → a = b)
    {k : Nat} (level : α → Nat) (bounded : ∀ a, level a < k) :
    (∀ a, code (level a) (length a) < k * (k + 1)) ∧
    (∀ a b, length a / width (level a) = length b / width (level b) →
      code (level a) (length a) = code (level b) (length b) → a = b) := by
  constructor
  · intro a
    exact Nat.lt_of_lt_of_le (code_interval (level a) (length a)).2
      (start_mono (show level a + 1 ≤ k by have := bounded a; omega))
  · intro a b quot same
    exact injective a b (quotient_code_injective quot same).2

#print axioms next_start
#print axioms code_interval
#print axioms strictly_separated
#print axioms quotient_code_injective
#print axioms fiber_code_bound

end PrimeCutoffFibers
