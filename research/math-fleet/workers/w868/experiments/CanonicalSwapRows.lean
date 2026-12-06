import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.PiLex

namespace W868.CriticalBlocks

variable {n : ℕ}

private def matrixWord (A : Fin n → Fin n → Bool) :
    Lex (Fin n → Lex (Fin n → ℕ)) :=
  toLex (fun i => toLex (fun j => (A i j).toNat))

private theorem word_increases {A B : Fin n → Fin n → Bool} (r s : Fin n)
    (rows : ∀ a < r, ∀ b, A a b = B a b)
    (cols : ∀ b < s, A r b = B r b)
    (old : A r s = false) (new : B r s = true) : matrixWord A < matrixWord B := by
  refine ⟨r, ?_, s, ?_, ?_⟩
  · intro a ha
    change (fun b => (A a b).toNat) = (fun b => (B a b).toNat)
    funext b
    rw [rows a ha b]
  · intro b hb
    exact congrArg Bool.toNat (cols b hb)
  · change (A r s).toNat < (B r s).toNat
    rw [old, new]
    decide

private theorem swap_increases (A : Fin n → Fin n → Bool)
    (sym : ∀ x y, A x y = A y x) (diag : ∀ x, A x x = false)
    (i j k : Fin n) (ij : i < j) (ki : k ≠ i) (kj : k ≠ j)
    (before : ∀ a < k, a ≠ i → a ≠ j → A i a = A j a)
    (old : A i k = false) (new : A j k = true) :
    matrixWord A < matrixWord (fun a b => A (Equiv.swap i j a) (Equiv.swap i j b)) := by
  let t := Equiv.swap i j
  have fix (a : Fin n) (ai : a ≠ i) (aj : a ≠ j) : t a = a :=
    Equiv.swap_apply_of_ne_of_ne ai aj
  have left : t i = j := Equiv.swap_apply_left i j
  have right : t j = i := Equiv.swap_apply_right i j
  have unchanged (a : Fin n) (ai : a < i) (ak : a < k) (b : Fin n) :
      A a b = A (t a) (t b) := by
    have aj := ai.trans ij
    rw [fix a ai.ne aj.ne]
    have agree := before a ak ai.ne aj.ne
    by_cases bi : b = i
    · subst b
      rw [left]
      exact (sym a i).trans (agree.trans (sym j a))
    by_cases bj : b = j
    · subst b
      rw [right]
      exact (sym a j).trans (agree.symm.trans (sym i a))
    rw [fix b bi bj]
  change matrixWord A < matrixWord (fun a b => A (t a) (t b))
  by_cases early : k < i
  · apply word_increases k i
    · intro a ha b
      exact unchanged a (ha.trans early) ha b
    · intro b hb
      rw [fix k ki kj, fix b hb.ne (hb.trans ij).ne]
    · exact (sym k i).trans old
    · rw [fix k ki kj, left]
      exact (sym k j).trans new
  · have ik : i < k := lt_of_le_of_ne (le_of_not_gt early) ki.symm
    apply word_increases i k
    · intro a ha b
      exact unchanged a ha (ha.trans ik) b
    · intro b hb
      rw [left]
      by_cases bi : b = i
      · subst b
        rw [left, diag, diag]
      by_cases bj : b = j
      · subst b
        rw [right]
        exact sym i j
      rw [fix b bi bj]
      exact before b hb bi bj
    · exact old
    · rw [left, fix k ki kj]
      exact new

/-- A relabelling preserving the vertex blocks satisfies every row-swap
symmetry clause in the finite SAT encoding. The first unequal entry outside
the switched columns has value one in the earlier row. -/
theorem canonical_swap_rows {K : Type*} (tag : Fin n → K) (A : Fin n → Fin n → Bool)
    (sym : ∀ x y, A x y = A y x) (diag : ∀ x, A x x = false) :
    ∃ p : Equiv.Perm (Fin n), (∀ x, tag (p x) = tag x) ∧
      ∀ i j, i < j → tag i = tag j → ∀ k, k ≠ i → k ≠ j →
        (∀ a < k, a ≠ i → a ≠ j → A (p i) (p a) = A (p j) (p a)) →
        A (p j) (p k) = true → A (p i) (p k) = true := by
  classical
  let P := {p : Equiv.Perm (Fin n) // ∀ x, tag (p x) = tag x}
  let score (p : P) := matrixWord (fun a b => A (p.val a) (p.val b))
  let identity : P := ⟨Equiv.refl _, fun _ => rfl⟩
  obtain ⟨p, _, maximal⟩ := Finset.exists_max_image (Finset.univ : Finset P) score
    ⟨identity, Finset.mem_univ _⟩
  refine ⟨p.val, p.property, ?_⟩
  intro i j ij kind k ki kj before new
  cases old : A (p.val i) (p.val k) with
  | true => rfl
  | false =>
    let t := Equiv.swap i j
    have same (x : Fin n) : tag (t x) = tag x := by
      by_cases xi : x = i
      · subst x
        exact (congrArg tag (Equiv.swap_apply_left i j)).trans kind.symm
      by_cases xj : x = j
      · subst x
        exact (congrArg tag (Equiv.swap_apply_right i j)).trans kind
      exact congrArg tag (Equiv.swap_apply_of_ne_of_ne xi xj)
    let q : P := ⟨t.trans p.val, fun x => (p.property (t x)).trans (same x)⟩
    have better : score p < score q :=
      swap_increases (fun a b => A (p.val a) (p.val b)) (fun a b => sym _ _)
        (fun a => diag _) i j k ij ki kj before old new
    exact (not_lt_of_ge (maximal q (Finset.mem_univ _)) better).elim

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.canonical_swap_rows
