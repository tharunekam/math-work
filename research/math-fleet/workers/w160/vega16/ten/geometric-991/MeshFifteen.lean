import ClosedMesh

/-! Integer separation of the fifteen remaining geometric simplices of the
W160 ten-class graph. Labels and vertex order are those of the original
triangulation. One involution and twelve homogeneous linear functionals
give a witness for each of the 225 ordered pairs. -/
namespace W160MeshFifteen
open scoped BigOperators

abbrev V := Fin 10
abbrev D := Fin 15
abbrev Vertex := Fin 24
abbrev N := Fin 12

def labels : D → ℕ := ![204, 205, 281, 289, 313, 332, 516, 531, 542, 547, 604, 642, 644, 648, 685]
def globalVertex : Vertex → ℕ := ![0, 1, 5, 6, 7, 8, 9, 16, 28, 29, 30, 35, 36, 37, 64, 65, 66, 67, 68, 70, 72, 73, 76, 77]
def vertex : Vertex → V → ℤ := ![![0, 0, 0, 0, 12, 12, 12, 12, 12, 0], ![0, 0, 0, 12, 12, 12, 12, 0, 12, 0], ![0, 0, 12, 0, 12, 12, 0, 12, 12, 0], ![0, 0, 12, 6, 6, 6, 6, 6, 6, 12], ![0, 0, 12, 12, 0, 0, 12, 12, 0, 12], ![0, 0, 12, 12, 0, 12, 12, 0, 0, 12], ![0, 0, 12, 12, 12, 0, 0, 12, 0, 12], ![0, 4, 16, 4, 4, 4, 4, 12, 4, 8], ![0, 12, 0, 0, 12, 0, 12, 12, 12, 0], ![0, 12, 0, 12, 12, 0, 0, 0, 12, 12], ![0, 12, 0, 12, 12, 0, 12, 0, 12, 0], ![0, 12, 12, 0, 0, 0, 12, 12, 0, 12], ![0, 12, 12, 0, 0, 12, 0, 0, 12, 12], ![0, 12, 12, 0, 0, 12, 12, 0, 0, 12], ![12, 0, 0, 0, 0, 12, 12, 12, 12, 0], ![12, 0, 0, 6, 6, 6, 6, 6, 6, 12], ![12, 0, 0, 12, 0, 0, 12, 12, 0, 12], ![12, 0, 0, 12, 12, 0, 0, 0, 12, 12], ![12, 0, 0, 12, 12, 0, 0, 12, 0, 12], ![12, 0, 4, 8, 4, 4, 4, 4, 4, 16], ![12, 0, 12, 0, 0, 12, 0, 0, 12, 12], ![12, 0, 12, 0, 0, 12, 0, 12, 12, 0], ![12, 12, 0, 0, 0, 0, 12, 12, 0, 12], ![12, 12, 0, 0, 0, 0, 12, 12, 12, 0]]
def indices : D → V → Vertex := ![![0, 1, 5, 9, 10, 14, 15, 16, 18, 20], ![0, 1, 5, 9, 10, 14, 16, 18, 20, 21], ![0, 2, 3, 4, 5, 6, 9, 10, 13, 20], ![0, 2, 4, 5, 6, 9, 10, 13, 20, 21], ![0, 2, 4, 6, 7, 9, 10, 13, 20, 21], ![0, 2, 4, 9, 10, 11, 12, 13, 20, 21], ![0, 4, 5, 6, 9, 12, 13, 18, 20, 21], ![0, 4, 5, 9, 10, 13, 16, 18, 20, 21], ![0, 4, 5, 9, 10, 16, 17, 18, 19, 20], ![0, 4, 5, 9, 12, 13, 16, 18, 20, 21], ![0, 4, 6, 7, 9, 10, 11, 13, 20, 21], ![0, 4, 8, 9, 10, 12, 13, 20, 21, 23], ![0, 4, 8, 9, 11, 12, 13, 20, 21, 23], ![0, 4, 9, 10, 13, 16, 18, 20, 21, 22], ![0, 5, 9, 10, 13, 14, 16, 18, 20, 21]]
def action : V → V := ![1, 0, 3, 2, 5, 4, 7, 6, 8, 9]
def normal : N → V → ℤ := ![![-9, -4, 1, 6, -9, 1, 1, 1, 6, 1], ![4, 9, -6, -1, -1, 9, -1, -1, -6, -1], ![1, 6, 1, -4, 1, 1, 1, 1, -4, 1], ![1, 1, 1, -9, 6, -4, 6, -4, -4, 6], ![1, 1, -4, 1, -4, 1, 1, 1, 1, 1], ![-6, -1, 4, -1, -1, -1, -1, -1, 4, -1], ![-1, -1, 9, -1, 4, -6, 4, -6, 4, -6], ![-1, -1, -1, 4, -1, 4, -1, -1, -1, -1], ![0, 1, 0, 0, 0, 1, 0, 0, -1, 0], ![-1, 0, 0, 0, -1, 0, 0, 0, 1, 0], ![0, 0, -1, 1, -1, 1, 0, 0, 0, 0], ![-1, 0, -1, 0, -1, 1, -1, 1, 0, 1]]
def witness : D → D → N := ![![4, 4, 0, 0, 0, 0, 7, 4, 4, 4, 0, 4, 4, 4, 4], ![4, 4, 0, 0, 0, 0, 7, 4, 4, 4, 0, 4, 4, 4, 4], ![1, 1, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 1], ![4, 4, 5, 5, 5, 5, 11, 4, 4, 4, 5, 4, 4, 4, 4], ![4, 4, 5, 5, 5, 5, 7, 4, 4, 4, 5, 4, 4, 4, 4], ![4, 4, 6, 6, 6, 6, 7, 4, 4, 4, 6, 4, 4, 4, 4], ![4, 4, 5, 5, 5, 5, 7, 4, 4, 4, 5, 4, 4, 4, 4], ![1, 1, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 1], ![7, 7, 5, 5, 5, 5, 7, 7, 3, 7, 5, 8, 8, 8, 7], ![7, 7, 5, 5, 5, 5, 7, 7, 3, 7, 5, 8, 8, 8, 7], ![7, 7, 5, 5, 5, 5, 7, 7, 7, 7, 5, 9, 9, 10, 7], ![4, 4, 0, 0, 0, 0, 7, 4, 4, 4, 0, 4, 4, 4, 4]]

def original (s : D) (i x : V) : ℤ := vertex (indices s i) x

def tangency (h : N) (v : Vertex) : ℤ := ∑ x, vertex v x * normal h x

def transformed (h : N) (v : Vertex) : ℤ := ∑ x, vertex v (action x) * normal h x

def sourceValue (s d : D) (i : V) : ℤ := transformed (witness s d) (indices s i)

def donorValue (s d : D) (i : V) : ℤ := tangency (witness s d) (indices d i)

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def leftTable : N → Vertex → ℤ := ![![0, 0, 60, 90, 120, 0, 120, 80, 0, 0, 0, 0, -60, -120, -60, -30, 0, 60, 0, 0, 0, 0, -120, -60], ![0, -60, 0, -60, -120, -120, 0, -40, 60, 0, 0, 0, -60, 0, 0, 60, 0, 60, 120, 40, 0, 0, 120, 60], ![0, 0, -60, -30, 0, 0, 0, -40, 0, 0, 0, 0, -60, 0, 60, 90, 120, 60, 120, 80, 0, 0, 120, 60], ![0, -60, -60, -30, 0, 0, 0, -40, -60, 0, -120, 0, 0, 0, 60, 90, 120, 0, 120, 80, 0, 0, 120, 0], ![0, -60, 0, 0, 0, -60, 0, 20, 60, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 60], ![0, 60, 0, 0, 0, 0, 0, -40, -60, 0, 0, -120, -60, -120, 0, 0, 0, 60, 0, 0, 0, 0, -120, -60], ![0, 60, 60, -30, 0, 0, 0, 0, -60, 0, 0, -120, 0, -120, 60, -30, 0, 0, 0, -40, 0, 120, -120, 0], ![0, 0, 60, 30, 0, 0, 60, 40, 0, 0, 0, 0, 0, 0, -60, -30, -60, 0, 0, -20, 0, 0, -60, -60], ![0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, -12, 0, 0, 12, 12, 12, 24, 12, 0, 0, 12, 0], ![0, 0, 0, 0, 0, -12, 0, -4, 0, 0, 0, -12, -12, -24, 0, 0, 0, 12, 0, 0, 0, 0, -12, 0], ![0, -12, 12, 6, 0, -12, 12, 12, 12, 0, 0, 12, 0, 0, -12, -6, -12, 0, 0, -4, 0, 0, 0, 0], ![0, 0, -12, 6, 0, 0, 0, -8, 0, 0, 0, 0, -12, 0, -12, 6, 0, 12, 0, 8, 0, -24, 0, -12]]
private def rightTable : N → Vertex → ℤ := ![![0, 60, 0, 60, 120, 120, 0, 40, -60, 0, 0, 0, 60, 0, 0, -60, 0, -60, -120, -40, 0, 0, -120, -60], ![0, 0, -60, -90, -120, 0, -120, -80, 0, 0, 0, 0, 60, 120, 60, 30, 0, -60, 0, 0, 0, 0, 120, 60], ![0, -60, 0, 0, 0, 0, 0, 40, 60, 0, 0, 120, 60, 120, 0, 0, 0, -60, 0, 0, 0, 0, 120, 60], ![0, -60, -60, 30, 0, 0, 0, 0, 60, 0, 0, 120, 0, 120, -60, 30, 0, 0, 0, 40, 0, -120, 120, 0], ![0, 0, -60, -30, 0, 0, -60, -40, 0, 0, 0, 0, 0, 0, 60, 30, 60, 0, 0, 20, 0, 0, 60, 60], ![0, 0, 60, 30, 0, 0, 0, 40, 0, 0, 0, 0, 60, 0, -60, -90, -120, -60, -120, -80, 0, 0, -120, -60], ![0, 60, 60, 30, 0, 0, 0, 40, 60, 0, 120, 0, 0, 0, -60, -90, -120, 0, -120, -80, 0, 0, -120, 0], ![0, 60, 0, 0, 0, 60, 0, -20, -60, 0, 0, -60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -60, -60], ![0, 0, 0, 0, 0, 12, 0, 4, 0, 0, 0, 12, 12, 24, 0, 0, 0, -12, 0, 0, 0, 0, 12, 0], ![0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 12, 0, 0, -12, -12, -12, -24, -12, 0, 0, -12, 0], ![0, 12, -12, -6, 0, 12, -12, -12, -12, 0, 0, -12, 0, 0, 12, 6, 12, 0, 0, 4, 0, 0, 0, 0], ![0, -12, 0, 0, 0, 0, 0, 0, -12, 0, -24, 0, 12, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, -12]]

private theorem leftEq : ∀ h v, transformed h v = leftTable h v := by decide +kernel
private theorem rightEq : ∀ h v, tangency h v = rightTable h v := by decide +kernel

private theorem tableSigns : ∀ s d : D,
    (∀ i : V, leftTable (witness s d) (indices s i) ≤ 0) ∧
    (∃ i : V, leftTable (witness s d) (indices s i) < 0) ∧
    (∀ i : V, 0 ≤ rightTable (witness s d) (indices d i)) := by decide +kernel

theorem signs (s d : D) : (∀ i, sourceValue s d i ≤ 0) ∧
    (∃ i, sourceValue s d i < 0) ∧ (∀ i, 0 ≤ donorValue s d i) := by
  simpa only [sourceValue, donorValue, leftEq, rightEq] using tableSigns s d

theorem expand (b : V → ℝ) (r : V → V → ℝ) (f : V → ℝ) :
    (∑ i, b i * (∑ x, r i x * f x)) = ∑ x, (∑ i, b i * r i x) * f x := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- A positive barycentric point in the source cannot, after the fixed graph
involution, have nonnegative barycentric coordinates in any of the fifteen
listed simplices. The argument is homogeneous in the coordinates. -/
theorem excludes (s d : D) (a b : V → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 ≤ b i) :
    ¬ (∀ x, (∑ i, a i * (original s i (action x) : ℝ)) =
              ∑ i, b i * (original d i x : ℝ)) := by
  intro eq
  obtain ⟨left, ⟨k, strict⟩, right⟩ := signs s d
  have neg : (∑ i, a i * (sourceValue s d i : ℝ)) < 0 :=
    W160ClosedMesh.strict_row a _ ha (fun i => by exact_mod_cast left i)
      ⟨k, by exact_mod_cast strict⟩
  have nonneg : 0 ≤ ∑ i, b i * (donorValue s d i : ℝ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (by exact_mod_cast right i)
  let f : V → ℝ := fun x => (normal (witness s d) x : ℝ)
  have same : (∑ i, a i * (sourceValue s d i : ℝ)) =
      ∑ i, b i * (donorValue s d i : ℝ) := by
    calc
      _ = ∑ x, (∑ i, a i * (original s i (action x) : ℝ)) * f x := by
        simpa [sourceValue, transformed, original, f] using
          expand a (fun i x => (original s i (action x) : ℝ)) f
      _ = ∑ x, (∑ i, b i * (original d i x : ℝ)) * f x :=
        Finset.sum_congr rfl fun x _ => congrArg (fun r : ℝ => r * f x) (eq x)
      _ = _ := by
        simpa [donorValue, tangency, original, f] using
          (expand b (fun i x => (original d i x : ℝ)) f).symm
  exact (not_lt_of_ge nonneg) (same ▸ neg)

end W160MeshFifteen
