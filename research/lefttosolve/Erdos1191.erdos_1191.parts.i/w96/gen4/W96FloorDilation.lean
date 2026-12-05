import FormalConjecturesUtil
import Mathlib.Algebra.Order.Floor.Semiring

/-! A strict order on distinct original pair sums survives real dilation by at least two. -/

namespace W96FloorDilation

/-- Round the dilated natural mark down to a natural number. -/
noncomputable def dilate (α : ℝ) (x : ℕ) : ℕ := ⌊α * (x : ℝ)⌋₊

theorem bounds {α : ℝ} (hα : 0 ≤ α) (x : ℕ) :
    (dilate α x : ℝ) ≤ α * x ∧ α * x < (dilate α x : ℝ) + 1 :=
  ⟨Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg x)), Nat.lt_floor_add_one _⟩

/-- More generally, a multiplier strictly larger than the spread of a pair's
rounding errors preserves the ordering between distinct original pair sums. -/
theorem ordered_sums_of_error {α E : ℝ} {f : ℕ → ℕ}
    (hα : 0 ≤ α) (error : ∀ n : ℕ, 0 ≤ α*(n : ℝ) - (f n : ℝ) ∧
      α*(n : ℝ) - (f n : ℝ) ≤ E) (room : 2*E < α)
    {a b c d : ℕ} (lt : a+b < c+d) : f a + f b < f c + f d := by
  have hn : a + b + 1 ≤ c + d := lt
  have gap : (a : ℝ) + b + 1 ≤ c + d := by exact_mod_cast hn
  have scaled := mul_le_mul_of_nonneg_left gap hα
  have result : (f a : ℝ) + f b < f c + f d := by
    linarith only [(error a).1, (error b).1, (error c).2, (error d).2, room, scaled]
  exact_mod_cast result

/-- The open endpoint in the floor error includes the boundary multiplier two. -/
theorem ordered_sums {α : ℝ} (hα : 2 ≤ α) {a b c d : ℕ} (lt : a+b < c+d) :
    dilate α a + dilate α b < dilate α c + dilate α d := by
  have pos : 0 ≤ α := by linarith
  have hn : a + b + 1 ≤ c + d := lt
  have gap : (a : ℝ) + b + 1 ≤ c + d := by exact_mod_cast hn
  have scaled := mul_le_mul_of_nonneg_left gap pos
  have result : (dilate α a : ℝ) + dilate α b < dilate α c + dilate α d := by
    linarith only [(bounds pos a).1, (bounds pos b).1, (bounds pos c).2, (bounds pos d).2, hα, scaled]
  exact_mod_cast result

/-- An increasing embedding of distinct pair sums sends every Sidon set to a Sidon set. -/
theorem sidon_image_of_ordered {S : Set ℕ} (hS : IsSidon S) {f : ℕ → ℕ}
    (order : ∀ a b c d : ℕ, a+b < c+d → f a+f b < f c+f d) : IsSidon (f '' S) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ eqn
  have original : a+c = b+d := by
    rcases lt_trichotomy (a+c) (b+d) with h | h | h
    · exact False.elim ((ne_of_lt (order a c b d h)) eqn)
    · exact h
    · exact False.elim ((ne_of_lt (order b d a c h)) eqn.symm)
  rcases hS a ha b hb c hc d hd original with ⟨u,v⟩ | ⟨u,v⟩
  · exact Or.inl ⟨congrArg f u, congrArg f v⟩
  · exact Or.inr ⟨congrArg f u, congrArg f v⟩

theorem sidon_image {α : ℝ} (hα : 2 ≤ α) {S : Set ℕ} (hS : IsSidon S) :
    IsSidon (dilate α '' S) :=
  sidon_image_of_ordered hS (fun _ _ _ _ h => ordered_sums hα h)

/-- Integer formula for the exceptional rational slopes 2-1/q below two. -/
def almostDouble (q x : ℕ) : ℕ := ((2*q-1)*x)/q

theorem almostDouble_ordered {q : ℕ} (hq : 0 < q) {a b c d : ℕ} (lt : a+b < c+d) :
    almostDouble q a + almostDouble q b < almostDouble q c + almostDouble q d := by
  let M := 2*q-1
  have ident (n : ℕ) : (M*n)%q + q*(almostDouble q n) = M*n := Nat.mod_add_div _ _
  have remBound (n : ℕ) : (M*n)%q < q := Nat.mod_lt _ hq
  by_contra! rev
  have high := Nat.mul_le_mul_left q rev
  have span := Nat.mul_le_mul_left M (show a+b+1 ≤ c+d from lt)
  simp only [Nat.mul_add, Nat.mul_one] at span high
  have ma := ident a
  have mb := ident b
  have mc := ident c
  have md := ident d
  have rc := remBound c
  have rd := remBound d
  have mulSize : M = 2*q-1 := rfl
  omega

theorem almostDouble_sidon {q : ℕ} (hq : 0 < q) {S : Set ℕ} (hS : IsSidon S) :
    IsSidon (almostDouble q '' S) :=
  sidon_image_of_ordered hS (fun _ _ _ _ h => almostDouble_ordered hq h)

end W96FloorDilation
