import E128Session82f0.Compact.Certificate

/-
Session sess-20261211-2255-82f0. Structural-list evaluation of the same integer
residual used by the accepted Compact checker. Original donor/certificate credit
remains with W9061604, W160, W17, @AmfixXx, and @sanchan. This file changes no
accepted definition or theorem. The executable cache is derived from s, g, d;
its exact pointwise identity with residual is proved below.
Uncompiled draft: strict compilation and fresh kernel replay are still required.
-/

set_option autoImplicit false

namespace E128Session82f0.Compact.FastResidual

open scoped BigOperators
universe u

def lookup {α : Type u} (fallback : α) : List α → ℕ → α
  | [], _ => fallback
  | x :: _, 0 => x
  | _ :: xs, n + 1 => lookup fallback xs n

def enumerate {α : Type u} : {n : ℕ} → (Fin n → α) → List α
  | 0, _ => []
  | n + 1, f => f 0 :: enumerate (fun i : Fin n => f i.succ)

theorem lookup_enumerate {α : Type u} (fallback : α) :
    ∀ {n : ℕ} (f : Fin n → α) (i : Fin n), lookup fallback (enumerate f) i.val = f i := by
  intro n
  induction n with
  | zero =>
      intro f i
      exact Fin.elim0 i
  | succ n ih =>
      intro f i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        exact ih (fun k => f k.succ) j

abbrev Row := List ℤ
abbrev Matrix := List Row

def vector (f : IVec) : Row := enumerate f
def matrix (f : IMat) : Matrix := enumerate (fun i => enumerate (f i))
def entry (a : Matrix) (i j : ℕ) : ℤ := lookup 0 (lookup [] a i) j

theorem entry_matrix (f : IMat) (i j : V) : entry (matrix f) i.val j.val = f i j := by
  unfold entry matrix
  rw [lookup_enumerate, lookup_enumerate]

/-- Missing entries mean zero. Padding makes the algebraic identities valid
for all lists, without trusting a run-time dimension assertion. -/
def addRow : Row → Row → Row
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addRow xs ys

def add : Matrix → Matrix → Matrix
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addRow x y :: add xs ys

def scaleRow (k : ℤ) (a : Row) : Row := a.map (fun x => k * x)
def scale (k : ℤ) (a : Matrix) : Matrix := a.map (scaleRow k)
def outer (a b : Row) : Matrix := a.map (fun x => scaleRow x b)

theorem lookup_addRow (a b : Row) (i : ℕ) :
    lookup 0 (addRow a b) i = lookup 0 a i + lookup 0 b i := by
  induction a generalizing b i with
  | nil => simp [addRow, lookup]
  | cons x xs ih =>
      cases b with
      | nil => simp [addRow, lookup]
      | cons y ys =>
          cases i with
          | zero => rfl
          | succ i => exact ih ys i

theorem entry_add (a b : Matrix) (i j : ℕ) :
    entry (add a b) i j = entry a i j + entry b i j := by
  induction a generalizing b i with
  | nil => simp [add, entry, lookup]
  | cons x xs ih =>
      cases b with
      | nil => simp [add, entry, lookup]
      | cons y ys =>
          cases i with
          | zero => exact lookup_addRow x y j
          | succ i => exact ih ys i

theorem lookup_scaleRow (k : ℤ) (a : Row) (i : ℕ) :
    lookup 0 (scaleRow k a) i = k * lookup 0 a i := by
  induction a generalizing i with
  | nil => simp [scaleRow, lookup]
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i

theorem entry_scale (k : ℤ) (a : Matrix) (i j : ℕ) :
    entry (scale k a) i j = k * entry a i j := by
  induction a generalizing i with
  | nil => simp [scale, entry, lookup]
  | cons x xs ih =>
      cases i with
      | zero => exact lookup_scaleRow k x j
      | succ i => exact ih i

theorem entry_outer (a b : Row) (i j : ℕ) :
    entry (outer a b) i j = lookup 0 a i * lookup 0 b j := by
  induction a generalizing i with
  | nil => simp [outer, entry, lookup]
  | cons x xs ih =>
      cases i with
      | zero => exact lookup_scaleRow x b j
      | succ i => exact ih i

def productMatrix {r : ℕ} (s : LinearSystem r) (p : ProductTerm r) : Matrix :=
  let a := vector (facet s p.left)
  let b := vector (facet s p.right)
  scale (p.weight : ℤ) (add (outer a b) (outer b a))

def squareMatrix (p : SquareTerm) : Matrix :=
  let a := vector p.normal
  scale (p.weight : ℤ) (add (outer a a) (outer a a))

def halfMatrix {r : ℕ} (g : Graph) (p : HalfTerm r) : Matrix :=
  scale (p.weight : ℤ) (matrix (energy2 g p.half))

theorem productMatrix_entry {r : ℕ} (s : LinearSystem r) (p : ProductTerm r) (i j : V) :
    entry (productMatrix s p) i.val j.val =
      (p.weight : ℤ) * symProd (facet s p.left) (facet s p.right) i j := by
  simp only [productMatrix, entry_scale, entry_add, entry_outer, vector, lookup_enumerate, symProd]
  ring

theorem squareMatrix_entry (p : SquareTerm) (i j : V) :
    entry (squareMatrix p) i.val j.val =
      (p.weight : ℤ) * symProd p.normal p.normal i j := by
  simp only [squareMatrix, entry_scale, entry_add, entry_outer, vector, lookup_enumerate, symProd]
  ring

theorem halfMatrix_entry {r : ℕ} (g : Graph) (p : HalfTerm r) (i j : V) :
    entry (halfMatrix g p) i.val j.val = (p.weight : ℤ) * energy2 g p.half i j := by
  simp only [halfMatrix, entry_scale, entry_matrix]

def sumMatrices (xs : List Matrix) : Matrix := xs.foldl add []

def sumEntries : List Matrix → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | x :: xs, i, j => entry x i j + sumEntries xs i j

theorem entry_foldl (xs : List Matrix) (acc : Matrix) (i j : ℕ) :
    entry (xs.foldl add acc) i j = entry acc i j + sumEntries xs i j := by
  induction xs generalizing acc with
  | nil => simp [sumEntries]
  | cons x xs ih =>
      change entry (xs.foldl add (add acc x)) i j =
        entry acc i j + (entry x i j + sumEntries xs i j)
      rw [ih, entry_add]
      exact add_assoc _ _ _

theorem entry_sumMatrices (xs : List Matrix) (i j : ℕ) :
    entry (sumMatrices xs) i j = sumEntries xs i j := by
  unfold sumMatrices
  rw [entry_foldl]
  simp [entry, lookup]

theorem sumEntries_enumerate : ∀ {n : ℕ} (f : Fin n → Matrix) (i j : ℕ),
    sumEntries (enumerate f) i j = ∑ t, entry (f t) i j := by
  intro n
  induction n with
  | zero =>
      intro f i j
      simp [enumerate, sumEntries]
  | succ n ih =>
      intro f i j
      rw [Fin.sum_univ_succ]
      change entry (f 0) i j + sumEntries (enumerate (fun t : Fin n => f t.succ)) i j =
        entry (f 0) i j + ∑ t : Fin n, entry (f t.succ) i j
      rw [ih]

/-- The only cached vectors/matrices are constructed from the actual original
facets, square normals and half matrices. No supplied cache is trusted. -/
def compute {r : ℕ} (s : LinearSystem r) (g : Graph) (d : Leaf r) : Matrix :=
  add
    (add
      (add (matrix (fun _ _ => 3200 * (d.den : ℤ)))
        (scale (-25) (sumMatrices (enumerate (fun t => productMatrix s (d.products t))))))
      (scale (-40000) (sumMatrices (enumerate (fun t => squareMatrix (d.squares t))))))
    (scale (-40000) (sumMatrices (enumerate (fun t => halfMatrix g (d.halves t)))))

theorem compute_entry {r : ℕ} (s : LinearSystem r) (g : Graph) (d : Leaf r) (i j : V) :
    entry (compute s g d) i.val j.val = residual s g d i j := by
  simp only [compute, entry_add, entry_matrix, entry_scale, entry_sumMatrices,
    sumEntries_enumerate, productMatrix_entry, squareMatrix_entry, halfMatrix_entry]
  unfold residual
  ring

def rowNonnegative (xs : Row) : Bool := xs.all (fun x => decide (0 ≤ x))
def allNonnegative (xs : Matrix) : Bool := xs.all rowNonnegative

theorem rowNonnegative_sound : ∀ xs : Row, rowNonnegative xs = true →
    ∀ i : ℕ, 0 ≤ lookup 0 xs i := by
  intro xs
  induction xs with
  | nil =>
      intro _h i
      simp [lookup]
  | cons x xs ih =>
      intro h i
      change (decide (0 ≤ x) && rowNonnegative xs) = true at h
      have hs := Bool.and_eq_true_iff.mp h
      cases i with
      | zero => exact of_decide_eq_true hs.1
      | succ i => exact ih hs.2 i

theorem allNonnegative_sound : ∀ xs : Matrix, allNonnegative xs = true →
    ∀ i j : ℕ, 0 ≤ entry xs i j := by
  intro xs
  induction xs with
  | nil =>
      intro _h i j
      simp [entry, lookup]
  | cons x xs ih =>
      intro h i j
      change (rowNonnegative x && allNonnegative xs) = true at h
      have hs := Bool.and_eq_true_iff.mp h
      cases i with
      | zero => exact rowNonnegative_sound x hs.1 j
      | succ i => exact ih hs.2 i j

/-- Denominator, positive mixture, and every original CheckHalf are unchanged.
Only residual evaluation is replaced by the proved structural-list computation. -/
def checkLeafFast {r : ℕ} (s : LinearSystem r) (g : Graph) (d : Leaf r) : Bool :=
  decide (0 < d.den ∧ 0 < d.halfCount ∧ (∑ t, (d.halves t).weight) = d.den ∧
    (∀ t, 0 < (d.halves t).weight ∧
      CheckHalf s (d.halves t).half (d.halves t).low (d.halves t).high)) &&
    allNonnegative (compute s g d)

theorem checkLeafFast_sound {r : ℕ} (s : LinearSystem r) (g : Graph) (d : Leaf r)
    (h : checkLeafFast s g d = true) : CheckLeaf s g d := by
  have parts := Bool.and_eq_true_iff.mp h
  have hhead := of_decide_eq_true parts.1
  refine ⟨hhead.1, hhead.2.1, hhead.2.2.1, hhead.2.2.2, ?_⟩
  intro i j
  rw [← compute_entry s g d i j]
  exact allNonnegative_sound (compute s g d) parts.2 i.val j.val

end E128Session82f0.Compact.FastResidual
