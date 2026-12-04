import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
Finite information about a fixed cut in an unbounded nested block profile.

The one-level pivot algorithm and its two basic proofs are adapted from
`Erdos591Proof.HeightTwoGame.cutPivot`, `pivotBounds`, and `cutPivotSpec`,
credited upstream to @aliuyar1234 in the Apache-2.0 repository
lefttosolve2/open-math-agents, commit
618a8ba165fb9d0097808c5bf546444d1790f289.

The nested construction does not predict the entire future profile and does
not assert that three adaptive pair games can be jointly realized.
-/

namespace W19BoundedPivot

def mass (ds : List ℕ) : ℕ := (ds.map (· + 1)).sum

def cutPivot (k : ℕ) (ds : List ℕ) : ℕ × ℕ :=
  match ds with
  | [] => (0, 0)
  | d :: rest =>
      if k ≤ d then (0, 0) else
        let p := cutPivot (k - (d + 1)) rest
        (p.1 + 1, p.2 + (d + 1))

theorem pivotBounds (k : ℕ) (ds : List ℕ) :
    (cutPivot k ds).1 ≤ (cutPivot k ds).2 ∧ (cutPivot k ds).2 ≤ k := by
  induction ds generalizing k with
  | nil => exact ⟨le_rfl, Nat.zero_le _⟩
  | cons d ds ih =>
      by_cases h : k ≤ d
      · simp [cutPivot, h]
      · obtain ⟨hj, hs⟩ := ih (k - (d + 1))
        simp only [cutPivot, if_neg h]
        omega

theorem cutPivotSpec (ds : List ℕ) (k : ℕ) (hk : k < mass ds) :
    ∃ pre d tail, ds = pre ++ d :: tail ∧
      cutPivot k ds = (pre.length, mass pre) ∧
      mass pre ≤ k ∧ k < mass pre + (d + 1) := by
  induction ds generalizing k with
  | nil => simp [mass] at hk
  | cons d ds ih =>
      by_cases h : k ≤ d
      · exact ⟨[], d, ds, rfl, by simp [cutPivot, h, mass],
          Nat.zero_le _, by simpa [mass] using Nat.lt_succ_of_le h⟩
      · simp only [mass, List.map_cons, List.sum_cons] at hk
        have hsmall : k - (d + 1) < mass ds := by
          unfold mass
          omega
        obtain ⟨pre, e, tail, he, hp, hl, hu⟩ := ih (k - (d + 1)) hsmall
        refine ⟨d :: pre, e, tail, congrArg (List.cons d) he, ?_, ?_, ?_⟩
        · simp [cutPivot, h, hp, mass, Nat.add_comm]
        · simp only [mass, List.map_cons, List.sum_cons]
          change mass pre ≤ k - (d + 1) at hl
          unfold mass at hl
          omega
        · simp only [mass, List.map_cons, List.sum_cons]
          unfold mass at hu
          omega

abbrev PivotCode (k : ℕ) := Fin (k + 1) × Fin (k + 1)

def boundedPivot (k : ℕ) (ds : List ℕ) : PivotCode k :=
  let p := cutPivot k ds
  let h := pivotBounds k ds
  (⟨p.1, Nat.lt_succ_of_le (h.1.trans h.2)⟩,
   ⟨p.2, Nat.lt_succ_of_le h.2⟩)

/-- The number of leaves in each outer block, encoded as a positive count
minus one. Nonempty outer blocks are required for the exact interpretation. -/
def outerCounts (blocks : List (List ℕ)) : List ℕ :=
  blocks.map (fun ds => mass ds - 1)

theorem mass_pos {ds : List ℕ} (h : ds ≠ []) : 0 < mass ds := by
  cases ds with
  | nil => exact (h rfl).elim
  | cons d ds => simp only [mass, List.map_cons, List.sum_cons]; omega

theorem outer_mass (blocks : List (List ℕ))
    (hne : ∀ ds ∈ blocks, ds ≠ []) :
    mass (outerCounts blocks) = (blocks.map mass).sum := by
  induction blocks with
  | nil => rfl
  | cons ds rest ih =>
      have hp := mass_pos (hne ds (by simp))
      have ht := ih (fun bs hb => hne bs (by simp [hb]))
      unfold mass at hp
      simp only [outerCounts, mass, List.map_cons, List.sum_cons] at ht ⊢
      omega

/-- Four bounded coordinates: outer index, preceding outer leaves, inner
index, and total leaves preceding the inner block containing the cut. -/
def nestedPivot (k : ℕ) (blocks : List (List ℕ)) : PivotCode k × PivotCode k :=
  let outer := boundedPivot k (outerCounts blocks)
  let ds := (blocks[outer.1.val]?).getD []
  let inner := boundedPivot (k - outer.2.val) ds
  (outer,
   (⟨inner.1.val, by have := inner.1.isLt; omega⟩,
    ⟨outer.2.val + inner.2.val, by
      have := outer.2.isLt
      have := inner.2.isLt
      omega⟩))

/-- The returned coordinates are a finite statistic even when all block
counts and the length of the whole profile are unbounded. -/
theorem nestedPivot_finite (k : ℕ) : Finite (PivotCode k × PivotCode k) :=
  inferInstance

theorem nestedPivot_outer (k : ℕ) (blocks : List (List ℕ)) :
    (nestedPivot k blocks).1 = boundedPivot k (outerCounts blocks) := rfl

theorem nestedPivot_before_cut (k : ℕ) (blocks : List (List ℕ)) :
    (nestedPivot k blocks).2.2.val ≤ k :=
  Nat.le_of_lt_succ (nestedPivot k blocks).2.2.isLt

end W19BoundedPivot
