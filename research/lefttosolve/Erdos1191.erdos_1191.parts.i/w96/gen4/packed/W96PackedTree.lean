import W96PackedGaps
import W96PackedMask

/-! Balanced encoding of sparse integers for the finite Sidon convolution certificate. -/

namespace W96PackedTree

inductive Tree where
  | leaf
  | node (delta : ℕ) (lo hi : Tree)
  deriving Repr

/-- Leaves have local coordinate zero. The right subtree uses the given translation. -/
def Tree.marks : Tree → List ℕ
  | .leaf => [0]
  | .node delta lo hi => lo.marks ++ hi.marks.map (fun n => delta + n)

/-- Evaluate the sparse binary tree by one shift and one addition at each node. -/
def Tree.eval (w : ℕ) : Tree → ℕ
  | .leaf => 1
  | .node delta lo hi => lo.eval w + (hi.eval w <<< (w * delta))

private def weight (B : ℕ) (xs : List ℕ) := (xs.map (fun x => B ^ x)).sum

private theorem weight_append (B : ℕ) (xs ys : List ℕ) :
    weight B (xs ++ ys) = weight B xs + weight B ys := by
  simp [weight]

private theorem weight_shift (B delta : ℕ) (xs : List ℕ) :
    weight B (xs.map (fun x => delta + x)) = weight B xs * B ^ delta := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    change B ^ (delta + x) + weight B (xs.map (fun t => delta + t)) =
      (B ^ x + weight B xs) * B ^ delta
    rw [ih, pow_add]
    ring

private theorem eval_eq_weight (tree : Tree) (w : ℕ) :
    tree.eval w = weight (2 ^ w) tree.marks := by
  induction tree with
  | leaf => simp [Tree.eval, Tree.marks, weight]
  | node delta lo hi hlo hhi =>
    simp only [Tree.eval, Tree.marks, weight_append, weight_shift, hlo, hhi,
      Nat.shiftLeft_eq, Nat.pow_mul]

private theorem list_sum_eq_finset (xs : List ℕ) (nd : xs.Nodup) (f : ℕ → ℕ) :
    (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp nd
    have hn' : x ∉ xs.toFinset := by simpa using hn
    simp [hn', ih hd]

/-- A tree encoding distinct marks evaluates to their forward polynomial value. -/
theorem eval_eq_forward (tree : Tree) (w : ℕ) (nd : tree.marks.Nodup) :
    tree.eval w = W96PackedGaps.forward tree.marks.toFinset (2 ^ w) := by
  rw [eval_eq_weight]
  exact list_sum_eq_finset tree.marks nd _

/-- List equality identifies a separately generated reflected tree. -/
theorem eval_eq_backward (tree reflected : Tree) (M w : ℕ) (nd : tree.marks.Nodup)
    (mirror : reflected.marks = (tree.marks.map (fun x => M - x)).reverse) :
    reflected.eval w = W96PackedGaps.backward tree.marks.toFinset M (2 ^ w) := by
  rw [eval_eq_weight, mirror]
  unfold weight W96PackedGaps.backward
  simp only [List.map_reverse, List.sum_reverse, List.map_map]
  exact list_sum_eq_finset tree.marks nd _

/-- Omit the central diagonal digit before testing the low-bit mask. -/
def check (tree reflected : Tree) (M w k : ℕ) : Bool :=
  let bits := (tree.eval w * reflected.eval w) >>> (w * (M + 1))
  (bits &&& W96PackedMask.mask w k) == bits

/-- A single successful masked product certifies the canonical Sidon predicate on all marks. -/
theorem isSidon_of_check (tree reflected : Tree) (M w k : ℕ)
    (nd : tree.marks.Nodup)
    (mirror : reflected.marks = (tree.marks.map (fun x => M - x)).reverse)
    (bound : ∀ x ∈ tree.marks, x ≤ M) (width : tree.marks.length < 2 ^ w)
    (ok : check tree reflected M w k = true) : IsSidon {x : ℕ | x ∈ tree.marks} := by
  let S := tree.marks.toFinset
  have hM : ∀ x ∈ S, x ≤ M := fun x hx => bound x (by simpa [S] using hx)
  have hB : S.card < 2 ^ w := (List.toFinset_card_le tree.marks).trans_lt width
  have maskOk : ((tree.eval w * reflected.eval w) >>> (w * (M + 1))) &&&
      W96PackedMask.mask w k = (tree.eval w * reflected.eval w) >>> (w * (M + 1)) := by
    simpa [check] using ok
  rw [eval_eq_forward tree w nd, eval_eq_backward tree reflected M w nd mirror] at maskOk
  have digits : ∀ d, 0 < d → d ≤ M →
      (W96PackedGaps.forward S (2 ^ w) * W96PackedGaps.backward S M (2 ^ w)) /
        (2 ^ w) ^ (M + d) % (2 ^ w) ≤ 1 := by
    intro d hd _
    have he : M + 1 + (d - 1) = M + d := by omega
    simpa only [he] using W96PackedMask.offset_digit_le_one maskOk (d - 1)
  intro a ha b hb c hc d hd he
  have ma : a ∈ S := by simpa [S] using ha
  have mb : b ∈ S := by simpa [S] using hb
  have mc : c ∈ S := by simpa [S] using hc
  have md : d ∈ S := by simpa [S] using hd
  rcases lt_trichotomy a b with hab | hab | hba
  · have hdc : d < c := by omega
    have same := W96PackedGaps.unique_gap_of_digit_le_one S M (2 ^ w) hM hB digits
      mb ma mc md hab hdc (by omega)
    simp only [Prod.mk.injEq] at same
    exact Or.inr ⟨same.2, same.1.symm⟩
  · exact Or.inl ⟨hab, by omega⟩
  · have hcd : c < d := by omega
    have same := W96PackedGaps.unique_gap_of_digit_le_one S M (2 ^ w) hM hB digits
      ma mb md mc hba hcd (by omega)
    simp only [Prod.mk.injEq] at same
    exact Or.inr ⟨same.1, same.2.symm⟩

end W96PackedTree
