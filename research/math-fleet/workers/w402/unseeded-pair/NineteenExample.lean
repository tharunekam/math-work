import Init

namespace W402.NineteenExample

/-- A simple extension by k edges, followed by the closing edge to root.
The already used vertices include the root and the current endpoint. -/
inductive Closes (neighbors : Nat → List Nat) (root : Nat) : Nat → Nat → List Nat → Prop
  | close {v : Nat} {seen : List Nat} (edge : root ∈ neighbors v) :
      Closes neighbors root 0 v seen
  | next {fuel v w : Nat} {seen : List Nat} (edge : w ∈ neighbors v)
      (fresh : w ∉ seen) (rest : Closes neighbors root fuel w (w :: seen)) :
      Closes neighbors root (fuel + 1) v seen

def closes (neighbors : Nat → List Nat) (root : Nat) : Nat → Nat → List Nat → Bool
  | 0, v, _ => decide (root ∈ neighbors v)
  | fuel+1, v, seen =>
    (neighbors v).any (fun w => decide (w ∉ seen) && closes neighbors root fuel w (w :: seen))

theorem detects {neighbors : Nat → List Nat} {root fuel v : Nat} {seen : List Nat}
    (path : Closes neighbors root fuel v seen) : closes neighbors root fuel v seen = true := by
  induction path with
  | close edge => exact decide_eq_true edge
  | @next k v w seen edge fresh _ ih =>
    exact List.any_eq_true.mpr ⟨w,edge,Bool.and_eq_true_iff.mpr ⟨decide_eq_true fresh,ih⟩⟩

def neighbors : Nat → List Nat
  | 0 => [2, 3]
  | 1 => [4, 5]
  | 2 => [0, 6, 7]
  | 3 => [0, 8, 9]
  | 4 => [1, 5, 10]
  | 5 => [1, 4, 11]
  | 6 => [2, 7, 11]
  | 7 => [2, 6, 18]
  | 8 => [3, 10, 14]
  | 9 => [3, 12, 13]
  | 10 => [4, 8, 12]
  | 11 => [5, 6, 17]
  | 12 => [9, 10, 13]
  | 13 => [9, 12, 14, 15]
  | 14 => [8, 13, 15]
  | 15 => [13, 14, 16]
  | 16 => [15, 17, 18]
  | 17 => [11, 16, 18]
  | 18 => [7, 16, 17]
  | _ => []

def noSmallRing (start : Nat) : Bool :=
  !(closes neighbors start 3 start [start]) && !(closes neighbors start 7 start [start])

def isNetwork : Prop :=
  (∀ i j : Fin 19, i.val ∈ neighbors j.val ↔ j.val ∈ neighbors i.val) ∧
  (∀ i : Fin 19, i.val ∉ neighbors i.val) ∧
  (∀ i : Fin 19, (neighbors i.val).length = if i.val < 2 then 2 else if i.val = 13 then 4 else 3)

theorem degrees_and_symmetry : isNetwork := by decide +kernel

private theorem root0 : noSmallRing 0 = true := by decide +kernel
private theorem root1 : noSmallRing 1 = true := by decide +kernel
private theorem root2 : noSmallRing 2 = true := by decide +kernel
private theorem root3 : noSmallRing 3 = true := by decide +kernel
private theorem root4 : noSmallRing 4 = true := by decide +kernel
private theorem root5 : noSmallRing 5 = true := by decide +kernel
private theorem root6 : noSmallRing 6 = true := by decide +kernel
private theorem root7 : noSmallRing 7 = true := by decide +kernel
private theorem root8 : noSmallRing 8 = true := by decide +kernel
private theorem root9 : noSmallRing 9 = true := by decide +kernel
private theorem root10 : noSmallRing 10 = true := by decide +kernel
private theorem root11 : noSmallRing 11 = true := by decide +kernel
private theorem root12 : noSmallRing 12 = true := by decide +kernel
private theorem root13 : noSmallRing 13 = true := by decide +kernel
private theorem root14 : noSmallRing 14 = true := by decide +kernel
private theorem root15 : noSmallRing 15 = true := by decide +kernel
private theorem root16 : noSmallRing 16 = true := by decide +kernel
private theorem root17 : noSmallRing 17 = true := by decide +kernel
private theorem root18 : noSmallRing 18 = true := by decide +kernel

theorem forbidden_small (i : Nat) (bound : i < 19) :
    ¬ Closes neighbors i 3 i [i] ∧ ¬ Closes neighbors i 7 i [i] := by
  have checked : noSmallRing i = true := by
    match i with
    | 0 => exact root0
    | 1 => exact root1
    | 2 => exact root2
    | 3 => exact root3
    | 4 => exact root4
    | 5 => exact root5
    | 6 => exact root6
    | 7 => exact root7
    | 8 => exact root8
    | 9 => exact root9
    | 10 => exact root10
    | 11 => exact root11
    | 12 => exact root12
    | 13 => exact root13
    | 14 => exact root14
    | 15 => exact root15
    | 16 => exact root16
    | 17 => exact root17
    | 18 => exact root18
    | k+19 => omega
  unfold noSmallRing at checked
  have fail := Bool.and_eq_true_iff.mp checked
  constructor
  · intro h
    have no := fail.1
    rw [detects h] at no
    contradiction
  · intro h
    have no := fail.2
    rw [detects h] at no
    contradiction

theorem no_four_ring (f : Fin 4 → Nat) (inside : ∀ i, f i < 19)
    (distinct : ∀ i j, f i = f j → i = j)
    (edges : ∀ i, f (i+1) ∈ neighbors (f i)) : False := by
  have neq (i j : Fin 4) (different : i ≠ j) : f i ≠ f j :=
    fun equal => different (distinct i j equal)
  apply (forbidden_small (f 0) (inside 0)).1
  apply Closes.next (w := f 1) (edges 0)
  · simp [neq 1 0 (by decide)]
  apply Closes.next (w := f 2) (edges 1)
  · simp [neq 2 0 (by decide), neq 2 1 (by decide)]
  apply Closes.next (w := f 3) (edges 2)
  · simp [neq 3 0 (by decide), neq 3 1 (by decide), neq 3 2 (by decide)]
  exact Closes.close (edges 3)

theorem no_eight_ring (f : Fin 8 → Nat) (inside : ∀ i, f i < 19)
    (distinct : ∀ i j, f i = f j → i = j)
    (edges : ∀ i, f (i+1) ∈ neighbors (f i)) : False := by
  have neq (i j : Fin 8) (different : i ≠ j) : f i ≠ f j :=
    fun equal => different (distinct i j equal)
  apply (forbidden_small (f 0) (inside 0)).2
  apply Closes.next (w := f 1) (edges 0)
  · simp [neq 1 0 (by decide)]
  apply Closes.next (w := f 2) (edges 1)
  · simp [neq 2 0 (by decide), neq 2 1 (by decide)]
  apply Closes.next (w := f 3) (edges 2)
  · simp [neq 3 0 (by decide), neq 3 1 (by decide), neq 3 2 (by decide)]
  apply Closes.next (w := f 4) (edges 3)
  · simp [neq 4 0 (by decide), neq 4 1 (by decide), neq 4 2 (by decide), neq 4 3 (by decide)]
  apply Closes.next (w := f 5) (edges 4)
  · simp [neq 5 0 (by decide), neq 5 1 (by decide), neq 5 2 (by decide), neq 5 3 (by decide), neq 5 4 (by decide)]
  apply Closes.next (w := f 6) (edges 5)
  · simp [neq 6 0 (by decide), neq 6 1 (by decide), neq 6 2 (by decide), neq 6 3 (by decide), neq 6 4 (by decide), neq 6 5 (by decide)]
  apply Closes.next (w := f 7) (edges 6)
  · simp [neq 7 0 (by decide), neq 7 1 (by decide), neq 7 2 (by decide), neq 7 3 (by decide), neq 7 4 (by decide), neq 7 5 (by decide), neq 7 6 (by decide)]
  exact Closes.close (edges 7)

theorem exhibits_sixteen : Closes neighbors 0 15 0 [0] := by
  apply Closes.next (w := 2) (by decide) (by decide)
  apply Closes.next (w := 6) (by decide) (by decide)
  apply Closes.next (w := 7) (by decide) (by decide)
  apply Closes.next (w := 18) (by decide) (by decide)
  apply Closes.next (w := 16) (by decide) (by decide)
  apply Closes.next (w := 17) (by decide) (by decide)
  apply Closes.next (w := 11) (by decide) (by decide)
  apply Closes.next (w := 5) (by decide) (by decide)
  apply Closes.next (w := 1) (by decide) (by decide)
  apply Closes.next (w := 4) (by decide) (by decide)
  apply Closes.next (w := 10) (by decide) (by decide)
  apply Closes.next (w := 12) (by decide) (by decide)
  apply Closes.next (w := 13) (by decide) (by decide)
  apply Closes.next (w := 9) (by decide) (by decide)
  apply Closes.next (w := 3) (by decide) (by decide)
  exact Closes.close (by decide)

end W402.NineteenExample
#print axioms W402.NineteenExample.detects
#print axioms W402.NineteenExample.degrees_and_symmetry
#print axioms W402.NineteenExample.forbidden_small
#print axioms W402.NineteenExample.no_four_ring
#print axioms W402.NineteenExample.no_eight_ring
#print axioms W402.NineteenExample.exhibits_sixteen
