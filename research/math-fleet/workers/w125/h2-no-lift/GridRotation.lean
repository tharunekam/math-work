import Init

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace A087597.W125.GridRotation

/-- The digit at a grid point indexed by j when the base tail begins with d. -/
def headDigit (N j d : Nat) : Nat := (10 * j + d) / N

/-- The index after advancing an ordinary decimal phase. -/
def nextIndex (N j d : Nat) : Nat := (10 * j + d) % N

/-- Absolute difference across the two input digits, including the index change. -/
def edgeDigit (N j d f : Nat) : Nat :=
  let a := headDigit N j d
  let b := headDigit N (nextIndex N j d) f
  (a - b) + (b - a)

/-- For grid sizes 3 and 9, a common edge value forces the second tail digit
to be divisible by the grid size. The finite computations reduce in the kernel. -/
theorem three : ∀ d f : Fin 10,
    (∀ j : Fin 3, edgeDigit 3 j.val d.val f.val = edgeDigit 3 0 d.val f.val) →
    f.val % 3 = 0 := by decide

theorem nine : ∀ d f : Fin 10,
    (∀ j : Fin 9, edgeDigit 9 j.val d.val f.val = edgeDigit 9 0 d.val f.val) →
    f.val % 9 = 0 := by decide

/-- Divisibility of the base-tail digit makes the index invariant at both grid sizes. -/
theorem invariantThree : ∀ (j : Fin 3) (d : Fin 10),
    d.val % 3 = 0 → nextIndex 3 j.val d.val = j.val := by decide

theorem invariantNine : ∀ (j : Fin 9) (d : Fin 10),
    d.val % 9 = 0 → nextIndex 9 j.val d.val = j.val := by decide


/-- Once all incoming grid edges agree, every phase from the first shift onward
keeps the same sorted index. A grid orbit containing a different index is excluded. -/
theorem fixedTail {N : Nat} {digit : Nat → Fin 10} {index : Nat → Fin N}
    (divisible : ∀ d f : Fin 10,
      (∀ j : Fin N, edgeDigit N j.val d.val f.val = edgeDigit N 0 d.val f.val) →
      f.val % N = 0)
    (fixed : ∀ (j : Fin N) (d : Fin 10), d.val % N = 0 →
      nextIndex N j.val d.val = j.val)
    (edges : ∀ (k : Nat) (j : Fin N),
      edgeDigit N j.val (digit k).val (digit (k+1)).val =
      edgeDigit N 0 (digit k).val (digit (k+1)).val)
    (advance : ∀ k : Nat, (index (k+1)).val = nextIndex N (index k).val (digit k).val) :
    ∀ k : Nat, index (k+1) = index 1 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    apply Fin.ext
    calc
      (index (k+1+1)).val = nextIndex N (index (k+1)).val (digit (k+1)).val := advance (k+1)
      _ = (index (k+1)).val := fixed _ _ (divisible _ _ (edges k))
      _ = (index 1).val := congrArg Fin.val ih

#print axioms fixedTail

#print axioms three
#print axioms nine
#print axioms invariantThree
#print axioms invariantNine

end A087597.W125.GridRotation

