import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace Erdos77PaleySeventeen

def adjacency : Matrix (Fin 17) (Fin 17) ℤ := fun i j =>
  if ([(1:ℕ),2,4,8,9,13,15,16]).contains ((j.val+17-i.val)%17) then 1 else 0

def r₁ : Fin 9 → Fin 17 := ![0,1,2,3,4,5,6,7,8]
def c₁ : Fin 9 → Fin 17 := ![0,9,10,11,12,13,14,15,16]
def r₂ : Fin 9 → Fin 17 := ![0,1,2,3,4,5,6,7,9]
def c₂ : Fin 9 → Fin 17 := ![0,8,10,11,12,13,14,15,16]

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
private abbrev Op (n : ℕ) := Fin n × Fin n × ℤ
private def raw {n : ℕ} (v : Array ℤ) : Sq n := fun i j => v.getD (i.val*n+j.val) 0

private def step {n : ℕ} (A : Sq n) (o : Op n) : Sq n :=
  if o.1=o.2.1 then A else A.updateRow o.1 (A o.1+o.2.2 • A o.2.1)

private def run {n : ℕ} (A : Sq n) : List (Op n) → Sq n
  | [] => A
  | o::xs => run (step A o) xs

private theorem step_det {n : ℕ} (A : Sq n) (o : Op n) : (step A o).det=A.det := by
  by_cases h : o.1=o.2.1
  · simp [step,h]
  · simpa only [step,if_neg h] using Matrix.det_updateRow_add_smul_self A h o.2.2

private theorem run_det {n : ℕ} (A : Sq n) (os : List (Op n)) : (run A os).det=A.det := by
  induction os generalizing A with
  | nil => rfl
  | cons o os ih => exact (ih (step A o)).trans (step_det A o)

private def table {m n : ℕ} {K : Type*} [DecidableEq K]
    (A B : Matrix (Fin m) (Fin n) K) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

private theorem table_sound {m n : ℕ} {K : Type*} [DecidableEq K]
    (A B : Matrix (Fin m) (Fin n) K) (h : table A B = true) : A = B := by
  unfold table at h
  funext i j
  have row := List.all_eq_true.mp h i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp row j (List.mem_finRange j))

private theorem chunk {n : ℕ} (A B : Sq n) (os : List (Op n))
    (h : table (run A os) B = true) : A.det = B.det :=
  (run_det A os).symm.trans (congrArg Matrix.det (table_sound _ _ h))

private theorem triangular {n : ℕ} (A : Sq n) (d : ℤ)
    (h : table (Matrix.of (fun i j => if j < i then A i j else 0)) 0 = true)
    (prod : (∏ i, A i i) = d) : A.det = d := by
  have e := table_sound _ _ h
  apply Eq.trans (Matrix.det_of_isUpperTriangular ?_) prod
  intro i j hij
  have val := congrFun (congrFun e i) j
  simpa [show j < i from hij] using val

-- Every stored block of row operations is checked entry by entry by the kernel.
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def z0_0 : Sq 9 := raw #[0,1,0,0,0,1,0,1,1,1,1,1,0,0,0,1,0,1,1,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,1,0,0,0,1,1,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,0,0,0,1,1,0,0,1,0,1,0,0,0,1,1,1,1,1,0,1,0,0,0,1]
private def z0_1 : Sq 9 := raw #[1,1,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,-1,0,1,0,0,-1,1,-1,0,0,0,1,1,0,0,0,1,0,-1,-1,0,1,1,-1,0,-1,0,1,0,0,0,1,1,0,0,0,0,1,0,0,0,1,1,0,0,1,0,1,0,0,0,1,1,1,1,1,0,1,0,0,0,1]
private def z0_2 : Sq 9 := raw #[1,1,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,0,1,0,1,-1,2,0,0,0,0,1,1,0,0,0,1,0,0,-1,0,1,2,-1,1,0,0,0,0,0,0,0,1,-1,-1,0,0,1,0,0,0,1,1,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,1,0,-1,0,0]
private def z0_3 : Sq 9 := raw #[1,1,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,-1,0,1,2,-1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,-1,1,-2,1,0,0,0,0,0,0,1,-1,-1,0,0,0,0,1,2,0,2,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,1,0,-1,0,0]
private def z0_4 : Sq 9 := raw #[1,1,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,-1,0,1,2,-1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,-1,1,-2,1,0,0,0,0,0,3,0,3,-2,0,0,0,0,0,3,-1,4,-1,0,0,0,0,0,-2,1,-2,0,0,0,0,0,0,1,-2,2,-1]
private def z0_5 : Sq 9 := raw #[1,1,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,-1,0,1,2,-1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,-1,1,-2,1,0,0,0,0,0,-2,1,-2,0,0,0,0,0,0,0,-1,1,1,0,0,0,0,0,-3,1,-4,1,0,0,0,0,0,1,-2,2,-1]
private def z0_6 : Sq 9 := raw #[1,1,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,-1,0,1,2,-1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,-1,1,-2,1,0,0,0,0,0,-1,0,-2,1,0,0,0,0,0,0,-1,1,1,0,0,0,0,0,0,-1,-2,2,0,0,0,0,0,1,-2,2,-1]
private def z0_7 : Sq 9 := raw #[1,1,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,-1,0,1,2,-1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,-1,1,-2,1,0,0,0,0,0,-1,0,-2,1,0,0,0,0,0,0,-1,1,1,0,0,0,0,0,0,0,-5,-1,0,0,0,0,0,0,0,3,-1]
private def z0_8 : Sq 9 := raw #[1,1,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,-1,0,1,2,-1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,-1,1,-2,1,0,0,0,0,0,-1,0,-2,1,0,0,0,0,0,0,-1,1,1,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,2,2]
private def z0_9 : Sq 9 := raw #[1,1,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,-1,0,1,2,-1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,-1,1,-2,1,0,0,0,0,0,-1,0,-2,1,0,0,0,0,0,0,-1,1,1,0,0,0,0,0,0,0,1,-3,0,0,0,0,0,0,0,0,8]
private theorem val0 : z0_0.det=(8 : ℤ) := by
  calc
    _ = z0_1.det := chunk z0_0 z0_1 [(0,1,1),(1,0,-1),(0,1,1),(2,0,-1),(4,0,-1)] (by decide +kernel)
    _ = z0_2.det := chunk z0_1 z0_2 [(8,0,-1),(2,1,-1),(4,1,-1),(5,1,1),(7,1,1)] (by decide +kernel)
    _ = z0_3.det := chunk z0_2 z0_3 [(2,4,1),(4,2,-1),(2,4,1),(6,2,1),(4,3,1)] (by decide +kernel)
    _ = z0_4.det := chunk z0_3 z0_4 [(7,3,-1),(6,4,-1),(7,4,1),(8,4,-1),(5,6,1)] (by decide +kernel)
    _ = z0_5.det := chunk z0_4 z0_5 [(6,5,-1),(5,6,1),(5,7,1),(7,5,-1),(5,7,1)] (by decide +kernel)
    _ = z0_6.det := chunk z0_5 z0_6 [(7,5,-1),(5,7,1),(7,5,-1),(5,7,1),(7,5,2)] (by decide +kernel)
    _ = z0_7.det := chunk z0_6 z0_7 [(8,5,1),(7,6,-1),(8,6,-2),(7,8,1),(8,7,-1)] (by decide +kernel)
    _ = z0_8.det := chunk z0_7 z0_8 [(7,8,1),(8,7,1),(7,8,1),(8,7,-1),(7,8,1)] (by decide +kernel)
    _ = z0_9.det := chunk z0_8 z0_9 [(8,7,-2)] (by decide +kernel)
    _ = (8 : ℤ) := triangular z0_9 _ (by decide +kernel) (by decide +kernel)

theorem first_border : (adjacency.submatrix r₁ c₁).det=(8 : ℤ) := by
  have e : (adjacency.submatrix r₁ c₁)=z0_0 := by
    exact table_sound (adjacency.submatrix r₁ c₁) z0_0 (by decide +kernel)
  rw [e]
  exact val0

private def z1_0 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,1,1,1,0,0,0,1,0,1,1,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,1,0,0,0,1,1,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,0,0,0,1,1,0,0,1,0,1,0,0,0,1,1,1,1,1,0,1,0,0,0,1]
private def z1_1 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,0,1,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,0,0,-1,0,0,1,0,0,-1,0,0,1,0,0,0,1,1,0,0,1,0,1,0,0,0,1,1,0,1,1,0,1,0,0,0,1]
private def z1_2 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,0,1,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,1,0,1,0,1,-1,0,0,0,-1,0,0,1,0,0,0,0,0,2,0,0,-1,2,0,0,0,0,0,1,0,-1,0,0]
private def z1_3 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,0,1,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,2,0,1,-2,0,0,0,0,0,-1,1,0,1,0,0,0,0,-2,0,-1,2,-2,0,0,0,0,1,0,-1,0,0]
private def z1_4 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,0,1,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,-1,1,0,1,0,0,0,0,0,-2,0,-1,2,0,0,0,0,0,2,-1,2,-2,0,0,0,0,0,-1,-1,0,0]
private def z1_5 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,0,1,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,-1,1,0,1,0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,-2,0,-1]
private def z1_6 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,0,1,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,-1,1,0,1,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,-2,-1,0,0,0,0,0,0,0,1,-1]
private def z1_7 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,0,1,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,-1,1,0,1,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,3]
private theorem val1 : z1_0.det=(-3 : ℤ) := by
  calc
    _ = z1_1.det := chunk z1_0 z1_1 [(1,0,-1),(2,0,-1),(4,0,-1),(8,0,-1),(5,1,-1)] (by decide +kernel)
    _ = z1_2.det := chunk z1_1 z1_2 [(7,1,-1),(8,1,-1),(5,2,1),(6,2,-1),(7,2,1)] (by decide +kernel)
    _ = z1_3.det := chunk z1_2 z1_3 [(5,3,-1),(6,3,1),(7,3,-2),(5,4,1),(6,4,-1)] (by decide +kernel)
    _ = z1_4.det := chunk z1_3 z1_4 [(7,4,2),(8,4,-1),(5,6,1),(6,5,-1),(5,6,1)] (by decide +kernel)
    _ = z1_5.det := chunk z1_4 z1_5 [(6,5,-2),(7,5,2),(8,5,-1),(6,7,1),(7,6,-1)] (by decide +kernel)
    _ = z1_6.det := chunk z1_5 z1_6 [(6,7,1),(7,6,-2),(8,6,2),(8,7,1),(7,8,1)] (by decide +kernel)
    _ = z1_7.det := chunk z1_6 z1_7 [(8,7,-1),(7,8,1),(8,7,-3)] (by decide +kernel)
    _ = (-3 : ℤ) := triangular z1_7 _ (by decide +kernel) (by decide +kernel)

theorem first_cofactor : ((adjacency.submatrix r₁ c₁).updateRow 0 (Pi.single 0 (1:ℤ))).det=(-3 : ℤ) := by
  have e : ((adjacency.submatrix r₁ c₁).updateRow 0 (Pi.single 0 (1:ℤ)))=z1_0 := by
    exact table_sound ((adjacency.submatrix r₁ c₁).updateRow 0 (Pi.single 0 (1:ℤ))) z1_0 (by decide +kernel)
  rw [e]
  exact val1

private def z2_0 : Sq 8 := raw #[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,1,0,1,0,0,0,1,1,1,1,0,1,0,0,0,1]
private def z2_1 : Sq 8 := raw #[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,0,0,1,0,1,0,1,-1,0,0,-1,0,0,1,0,0,0,-1,1,0,0,-1,1,0,0,0,0,1,0,-1,0,0]
private def z2_2 : Sq 8 := raw #[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,0,0,0,0,2,0,1,-2,0,0,0,1,0,1,0,1,0,0,0,-2,0,-1,2,-2,0,0,0,1,0,-1,0,0]
private def z2_3 : Sq 8 := raw #[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,0,0,0,0,1,1,1,-1,0,0,0,0,-2,0,-1,2,0,0,0,0,2,-1,2,-2,0,0,0,0,-1,-1,0,0]
private def z2_4 : Sq 8 := raw #[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,0,0,0,0,-1,1,0,1,0,0,0,0,0,-1,1,0,0,0,0,0,0,1,2,0,0,0,0,0,0,-2,0,-1]
private def z2_5 : Sq 8 := raw #[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,0,0,0,0,-1,1,0,1,0,0,0,0,0,1,2,0,0,0,0,0,0,0,-3,0,0,0,0,0,0,0,1,-1]
private def z2_6 : Sq 8 := raw #[1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,0,0,0,0,-1,1,0,1,0,0,0,0,0,1,2,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,3]
private theorem val2 : z2_0.det=(-3 : ℤ) := by
  calc
    _ = z2_1.det := chunk z2_0 z2_1 [(4,0,-1),(6,0,-1),(7,0,-1),(4,1,1),(5,1,-1)] (by decide +kernel)
    _ = z2_2.det := chunk z2_1 z2_2 [(6,1,1),(4,2,-1),(5,2,1),(6,2,-2),(4,3,1)] (by decide +kernel)
    _ = z2_3.det := chunk z2_2 z2_3 [(5,3,-1),(6,3,2),(7,3,-1),(4,5,1),(5,4,-1)] (by decide +kernel)
    _ = z2_4.det := chunk z2_3 z2_4 [(4,5,1),(5,4,-2),(6,4,2),(7,4,-1),(5,6,1)] (by decide +kernel)
    _ = z2_5.det := chunk z2_4 z2_5 [(6,5,-1),(5,6,1),(6,5,-2),(7,5,2),(7,6,1)] (by decide +kernel)
    _ = z2_6.det := chunk z2_5 z2_6 [(6,7,1),(7,6,-1),(6,7,1),(7,6,-3)] (by decide +kernel)
    _ = (-3 : ℤ) := triangular z2_6 _ (by decide +kernel) (by decide +kernel)

theorem first_pivot : (adjacency.submatrix (fun i : Fin 8 => r₁ i.succ) (fun i : Fin 8 => c₁ i.succ)).det=(-3 : ℤ) := by
  have e : (adjacency.submatrix (fun i : Fin 8 => r₁ i.succ) (fun i : Fin 8 => c₁ i.succ))=z2_0 := by
    exact table_sound (adjacency.submatrix (fun i : Fin 8 => r₁ i.succ) (fun i : Fin 8 => c₁ i.succ)) z2_0 (by decide +kernel)
  rw [e]
  exact val2

private def z3_0 : Sq 9 := raw #[0,1,0,0,0,1,0,1,1,1,0,1,0,0,0,1,0,1,1,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,1,1,0,0,1,1,0,0,0,0,0,0,0,0,1,1,0,0,0,1,1,0,0,0,1,1,0,0,1,0,1,0,0,0,1,1,1,1,1,1,0,1,0,0,0]
private def z3_1 : Sq 9 := raw #[1,0,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,0,1,0,0,-1,1,-1,0,0,0,1,1,0,0,0,1,0,1,-1,0,1,1,-1,0,-1,0,0,0,0,0,1,1,0,0,0,1,1,0,0,0,1,1,0,0,1,0,1,0,0,0,1,1,1,1,1,1,0,1,0,0,0]
private def z3_2 : Sq 9 := raw #[1,0,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,0,1,0,0,-1,1,-1,0,0,0,1,1,0,0,0,1,0,0,-1,0,1,0,-1,-1,-2,0,0,0,0,0,1,1,0,0,0,0,1,0,0,-1,1,0,-1,0,0,0,1,0,-1,0,0,0,0,0,0,1,0,0,-1,-1,-2]
private def z3_3 : Sq 9 := raw #[1,0,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,-1,0,1,0,-1,-1,-2,0,0,0,1,1,0,0,0,1,0,0,0,0,1,0,1,-1,2,0,0,0,0,0,1,1,0,0,0,0,0,0,1,-1,0,-1,-3,0,0,0,1,0,-1,0,0,0,0,0,0,1,0,0,-1,-1,-2]
private def z3_4 : Sq 9 := raw #[1,0,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,-1,0,1,0,-1,-1,-2,0,0,0,1,1,0,0,0,1,0,0,0,0,1,0,1,-1,2,0,0,0,0,0,1,1,0,0,0,0,0,0,0,-1,-1,0,-5,0,0,0,0,0,-1,1,-1,1,0,0,0,0,0,0,0,-2,-1]
private def z3_5 : Sq 9 := raw #[1,0,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,-1,0,1,0,-1,-1,-2,0,0,0,1,1,0,0,0,1,0,0,0,0,1,0,1,-1,2,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,2,-1,1,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,-2,-1]
private def z3_6 : Sq 9 := raw #[1,0,1,0,0,0,1,0,1,0,-1,0,0,0,-1,0,-1,-1,0,0,-1,0,1,0,-1,-1,-2,0,0,0,1,1,0,0,0,1,0,0,0,0,1,0,1,-1,2,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,2,-1,1,0,0,0,0,0,0,0,-2,-1,0,0,0,0,0,0,0,0,-5]
private theorem val3 : z3_0.det=(20 : ℤ) := by
  calc
    _ = z3_1.det := chunk z3_0 z3_1 [(0,1,1),(1,0,-1),(0,1,1),(2,0,-1),(4,0,-1)] (by decide +kernel)
    _ = z3_2.det := chunk z3_1 z3_2 [(8,0,-1),(4,1,1),(6,1,1),(7,1,1),(8,1,1)] (by decide +kernel)
    _ = z3_3.det := chunk z3_2 z3_3 [(2,4,1),(4,2,-1),(2,4,1),(6,2,1),(4,3,1)] (by decide +kernel)
    _ = z3_4.det := chunk z3_3 z3_4 [(7,3,-1),(8,3,-1),(6,4,-1),(7,4,1),(8,4,1)] (by decide +kernel)
    _ = z3_5.det := chunk z3_4 z3_5 [(6,5,1),(7,5,1),(6,7,1),(7,6,-1),(6,7,1)] (by decide +kernel)
    _ = z3_6.det := chunk z3_5 z3_6 [(7,8,1),(8,7,-1),(7,8,1)] (by decide +kernel)
    _ = (20 : ℤ) := triangular z3_6 _ (by decide +kernel) (by decide +kernel)

theorem second_border : (adjacency.submatrix r₂ c₂).det=(20 : ℤ) := by
  have e : (adjacency.submatrix r₂ c₂)=z3_0 := by
    exact table_sound (adjacency.submatrix r₂ c₂) z3_0 (by decide +kernel)
  rw [e]
  exact val3

private def z4_0 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,1,0,1,0,0,0,1,0,1,1,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,1,1,0,0,1,1,0,0,0,0,0,0,0,0,1,1,0,0,0,1,1,0,0,0,1,1,0,0,1,0,1,0,0,0,1,1,1,1,1,1,0,1,0,0,0]
private def z4_1 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,1,0,1,1,1,0,1,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,1,0,0,1,1,0,0,0,0,0,0,0,0,1,1,0,0,0,1,1,0,0,0,1,1,0,0,1,0,1,0,0,0,1,1,0,1,1,1,0,1,0,0,0]
private def z4_2 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,0,0,1,1,0,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,-1,0,0,0,-1,0,-1,0,0,0,0,0,1,1,0,0,0,0,1,0,-1,-1,1,1,0,0,0,0,1,-1,-1,0,1,1,0,0,1,1,-1,0,0,0,0]
private def z4_3 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,0,0,1,1,0,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,-1,0,-1,1,-2,0,0,0,0,0,1,1,0,0,0,0,0,0,0,-1,1,0,1,0,0,0,1,-1,-1,0,1,1,0,0,0,0,-1,0,0,-1,0]
private def z4_4 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,0,0,1,1,0,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,-1,0,-1,1,-2,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,2,0,1,0,0,0,0,0,0,3,-1,4,0,0,0,0,0,0,1,-2,2]
private def z4_5 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,0,0,1,1,0,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,-1,0,-1,1,-2,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,-1,3,0,0,0,0,0,0,0,-2,5,0,0,0,0,0,0,1,-2,2]
private def z4_6 : Sq 9 := raw #[1,0,0,0,0,0,0,0,0,0,1,0,0,1,1,0,0,0,0,0,1,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,-1,0,-1,1,-2,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,-1,3,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,-7]
private theorem val4 : z4_0.det=(-7 : ℤ) := by
  calc
    _ = z4_1.det := chunk z4_0 z4_1 [(1,0,-1),(2,0,-1),(4,0,-1),(8,0,-1),(1,4,1)] (by decide +kernel)
    _ = z4_2.det := chunk z4_1 z4_2 [(4,1,-1),(1,4,1),(6,1,-1),(7,1,-1),(8,1,-1)] (by decide +kernel)
    _ = z4_3.det := chunk z4_2 z4_3 [(4,2,1),(6,2,-1),(8,2,-1),(4,3,-1),(6,3,1)] (by decide +kernel)
    _ = z4_4.det := chunk z4_3 z4_4 [(7,3,-1),(7,4,-2),(8,4,-1),(6,5,1),(7,5,1)] (by decide +kernel)
    _ = z4_5.det := chunk z4_4 z4_5 [(7,6,-1),(6,7,1),(7,6,-1),(6,7,1),(7,6,2)] (by decide +kernel)
    _ = z4_6.det := chunk z4_5 z4_6 [(8,6,-1),(7,8,1),(8,7,-1),(7,8,1),(8,7,2)] (by decide +kernel)
    _ = (-7 : ℤ) := triangular z4_6 _ (by decide +kernel) (by decide +kernel)

theorem second_cofactor : ((adjacency.submatrix r₂ c₂).updateRow 0 (Pi.single 0 (1:ℤ))).det=(-7 : ℤ) := by
  have e : ((adjacency.submatrix r₂ c₂).updateRow 0 (Pi.single 0 (1:ℤ)))=z4_0 := by
    exact table_sound ((adjacency.submatrix r₂ c₂).updateRow 0 (Pi.single 0 (1:ℤ))) z4_0 (by decide +kernel)
  rw [e]
  exact val4

private def z5_0 : Sq 8 := raw #[0,1,0,0,0,1,0,1,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,1,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,1,1,0,0,0,1,1,0,1,0,1,0,0,0,1,1,1,1,1,0,1,0,0,0]
private def z5_1 : Sq 8 := raw #[1,0,0,1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,-1,0,0,0,-1,0,-1,0,0,0,0,1,1,0,0,0,1,0,-1,-1,1,1,0,0,0,1,-1,-1,0,1,1,1,1,1,0,1,0,0,0]
private def z5_2 : Sq 8 := raw #[1,0,0,1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,-1,0,-1,1,-2,0,0,0,0,1,1,0,0,0,0,-1,-1,-1,1,0,0,0,0,1,-1,-1,0,1,1,0,0,0,-1,0,0,-1,0]
private def z5_3 : Sq 8 := raw #[1,0,0,1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,-1,0,-1,1,-2,0,0,0,0,1,1,0,0,0,0,0,0,0,2,0,1,0,0,0,0,-1,2,-1,4,0,0,0,0,0,1,-2,2]
private def z5_4 : Sq 8 := raw #[1,0,0,1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,-1,0,-1,1,-2,0,0,0,0,1,1,0,0,0,0,0,0,0,1,-1,3,0,0,0,0,0,-2,0,-1,0,0,0,0,0,1,-2,2]
private def z5_5 : Sq 8 := raw #[1,0,0,1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,-1,0,-1,1,-2,0,0,0,0,1,1,0,0,0,0,0,0,0,1,-1,3,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,2,-5]
private def z5_6 : Sq 8 := raw #[1,0,0,1,1,0,0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,-1,0,-1,1,-2,0,0,0,0,1,1,0,0,0,0,0,0,0,1,-1,3,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,-7]
private theorem val5 : z5_0.det=(-7 : ℤ) := by
  calc
    _ = z5_1.det := chunk z5_0 z5_1 [(0,3,1),(3,0,-1),(0,3,1),(5,0,-1),(6,0,-1)] (by decide +kernel)
    _ = z5_2.det := chunk z5_1 z5_2 [(7,0,-1),(3,1,1),(5,1,-1),(7,1,-1),(3,2,-1)] (by decide +kernel)
    _ = z5_3.det := chunk z5_2 z5_3 [(5,2,1),(6,2,-1),(6,3,-2),(7,3,-1),(5,4,1)] (by decide +kernel)
    _ = z5_4.det := chunk z5_3 z5_4 [(6,4,1),(6,5,-1),(5,6,1),(6,5,-1),(5,6,1)] (by decide +kernel)
    _ = z5_5.det := chunk z5_4 z5_5 [(6,5,2),(7,5,-1),(6,7,1),(7,6,-1),(6,7,1)] (by decide +kernel)
    _ = z5_6.det := chunk z5_5 z5_6 [(7,6,2)] (by decide +kernel)
    _ = (-7 : ℤ) := triangular z5_6 _ (by decide +kernel) (by decide +kernel)

theorem second_pivot : (adjacency.submatrix (fun i : Fin 8 => r₂ i.succ) (fun i : Fin 8 => c₂ i.succ)).det=(-7 : ℤ) := by
  have e : (adjacency.submatrix (fun i : Fin 8 => r₂ i.succ) (fun i : Fin 8 => c₂ i.succ))=z5_0 := by
    exact table_sound (adjacency.submatrix (fun i : Fin 8 => r₂ i.succ) (fun i : Fin 8 => c₂ i.succ)) z5_0 (by decide +kernel)
  rw [e]
  exact val5

def bordered (r c : Fin 9 → Fin 17) (d : ℤ) : Matrix (Fin 9) (Fin 9) ℤ :=
  let A := adjacency.submatrix r c
  A.updateRow 0 (A 0+d • Pi.single 0 1)

theorem first_diagonal (d : ℤ) : (bordered r₁ c₁ d).det=8-3*d := by
  unfold bordered
  rw [Matrix.det_updateRow_add,Matrix.updateRow_eq_self,Matrix.det_updateRow_smul,
    first_border,first_cofactor]
  ring

theorem second_diagonal (d : ℤ) : (bordered r₂ c₂ d).det=20-7*d := by
  unfold bordered
  rw [Matrix.det_updateRow_add,Matrix.updateRow_eq_self,Matrix.det_updateRow_smul,
    second_border,second_cofactor]
  ring

theorem common_modulus_dvd_four (m d : ℤ) (h₁ : m ∣ (bordered r₁ c₁ d).det)
    (h₂ : m ∣ (bordered r₂ c₂ d).det) : m ∣ 4 := by
  rw [first_diagonal] at h₁
  rw [second_diagonal] at h₂
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  exact ⟨3*y-7*x,by nlinarith⟩

end Erdos77PaleySeventeen
#print axioms Erdos77PaleySeventeen.first_border
#print axioms Erdos77PaleySeventeen.first_cofactor
#print axioms Erdos77PaleySeventeen.first_pivot
#print axioms Erdos77PaleySeventeen.second_border
#print axioms Erdos77PaleySeventeen.second_cofactor
#print axioms Erdos77PaleySeventeen.second_pivot
#print axioms Erdos77PaleySeventeen.first_diagonal
#print axioms Erdos77PaleySeventeen.second_diagonal
#print axioms Erdos77PaleySeventeen.common_modulus_dvd_four
