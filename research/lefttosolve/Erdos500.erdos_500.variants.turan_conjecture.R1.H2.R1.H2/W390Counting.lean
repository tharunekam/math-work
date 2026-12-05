import Mathlib

/-! # Counting four-vertex color patterns using triangle discrepancies -/

namespace W390Counting

variable {V : Type*} [Fintype V]

abbrev Face (V : Type*) := V → V → V → ℝ

def bounded (F : Face V) : Prop :=
  ∀ a b c, |F a b c| ≤ 1

/-- The three tests may inspect pairs of coordinates. The sums are unnormalized. -/
def cutBound (F G : Face V) (error : ℝ) : Prop :=
  ∀ A B C : V → V → ℝ,
    (∀ i j, |A i j| ≤ 1) → (∀ i j, |B i j| ≤ 1) → (∀ i j, |C i j| ≤ 1) →
      |∑ i : V, ∑ j : V, ∑ k : V,
        A i j * B i k * C j k * (F i j k - G i j k)| ≤ error

/-- Cyclic orientation of the four faces keeps a vertex rotation free of permutations
inside a face. This counts all ordered maps, including maps with repeated vertices. -/
def fourCount (A B C D : Face V) : ℝ :=
  ∑ x : V, ∑ y : V, ∑ z : V, ∑ w : V, A x y z * D w x y * C z w x * B y z w

private theorem sum_rotate (f : V → V → V → V → ℝ) :
    (∑ x : V, ∑ y : V, ∑ z : V, ∑ w : V, f x y z w) =
      ∑ y : V, ∑ z : V, ∑ w : V, ∑ x : V, f x y z w := by
  calc
    (∑ x : V, ∑ y : V, ∑ z : V, ∑ w : V, f x y z w) =
        ∑ y : V, ∑ x : V, ∑ z : V, ∑ w : V, f x y z w := Finset.sum_comm
    _ = ∑ y : V, ∑ z : V, ∑ x : V, ∑ w : V, f x y z w := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ y : V, ∑ z : V, ∑ w : V, ∑ x : V, f x y z w := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))

theorem fourCount_rotate (A B C D : Face V) : fourCount A B C D = fourCount B C D A := by
  unfold fourCount
  rw [sum_rotate (fun x y z w => A x y z * D w x y * C z w x * B y z w)]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Replacing one face changes the total by at most one discrepancy per choice of the
opposite vertex. All three remaining face weights restrict to tests on pairs. -/
theorem one_face (A B B' C D : Face V) (hA : bounded A) (hC : bounded C) (hD : bounded D)
    {b : ℝ} (hb : cutBound B B' b) :
    |fourCount A B C D - fourCount A B' C D| ≤ (Fintype.card V : ℝ) * b := by
  let f (x : V) : ℝ := ∑ y : V, ∑ z : V, ∑ w : V,
    A x y z * D w x y * C z w x * (B y z w - B' y z w)
  have point (x : V) : |f x| ≤ b := by
    exact hb (fun y z => A x y z) (fun y w => D w x y) (fun z w => C z w x)
      (fun y z => hA x y z) (fun y w => hD w x y) (fun z w => hC z w x)
  have diff : fourCount A B C D - fourCount A B' C D = ∑ x, f x := by
    simp only [fourCount, f, mul_sub, Finset.sum_sub_distrib]
  rw [diff, abs_le]
  constructor
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset V))
      (fun x _ => (abs_le.mp (point x)).1)
    simpa [nsmul_eq_mul] using h
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset V))
      (fun x _ => (abs_le.mp (point x)).2)
    simpa [nsmul_eq_mul] using h

/-- Simultaneous counting bound for four colored face weights. -/
theorem four_faces (A B C D A' B' C' D' : Face V)
    (hB : bounded B) (hC : bounded C) (hD : bounded D)
    (hA' : bounded A') (hB' : bounded B') (hC' : bounded C')
    {a b c d : ℝ} (ha : cutBound A A' a) (hb : cutBound B B' b)
    (hc : cutBound C C' c) (hd : cutBound D D' d) :
    |fourCount A B C D - fourCount A' B' C' D'| ≤
      (Fintype.card V : ℝ) * (a + b + c + d) := by
  have stepA : |fourCount A B C D - fourCount A' B C D| ≤ (Fintype.card V : ℝ) * a := by
    rw [← fourCount_rotate D A B C, ← fourCount_rotate D A' B C]
    exact one_face D A A' B C hD hB hC ha
  have stepB := one_face A' B B' C D hA' hC hD hb
  have stepC : |fourCount A' B' C D - fourCount A' B' C' D| ≤ (Fintype.card V : ℝ) * c := by
    rw [fourCount_rotate A' B' C D, fourCount_rotate A' B' C' D]
    exact one_face B' C C' D A' hB' hD hA' hc
  have stepD : |fourCount A' B' C' D - fourCount A' B' C' D'| ≤ (Fintype.card V : ℝ) * d := by
    rw [fourCount_rotate A' B' C' D, fourCount_rotate B' C' D A',
      fourCount_rotate A' B' C' D', fourCount_rotate B' C' D' A']
    exact one_face C' D D' A' B' hC' hA' hB' hd
  rw [abs_le] at stepA stepB stepC stepD ⊢
  constructor <;> linarith

end W390Counting
