import Std

/-!
The two columns are fibre intersection sizes of a base-block list. Six
common transversal rows contribute six to both column sums, zero to their
within-fibre pair counts, and six to the between-fibre dot product. This
kernel calculation excludes all possible remaining rows.
-/
namespace MO460505.Cyclic11

inductive Occupancy
  | zero | one | two | three
  deriving DecidableEq

def size : Occupancy → Nat
  | .zero => 0 | .one => 1 | .two => 2 | .three => 3

def internal : Occupancy → Nat
  | .zero | .one => 0 | .two => 1 | .three => 3

def freq (v : Occupancy) : List Occupancy → Nat
  | [] => 0
  | x :: xs => (if v = x then 1 else 0) + freq v xs

theorem columnIdentities (xs : List Occupancy) :
    (xs.map size).sum = freq .one xs + 2 * freq .two xs + 3 * freq .three xs ∧
    (xs.map internal).sum = freq .two xs + 3 * freq .three xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨ha, hb⟩ := ih
    cases x <;> simp [size, internal, freq] <;> omega

theorem noSingletons (xs : List Occupancy) (hs : (xs.map size).sum = 7)
    (hp : (xs.map internal).sum = 5) : freq .one xs = 0 := by
  obtain ⟨ha, hb⟩ := columnIdentities xs
  omega

def dot : List (Occupancy × Occupancy) → Nat
  | [] => 0
  | p :: ps => size p.1 * size p.2 + dot ps

theorem dotGap (rows : List (Occupancy × Occupancy))
    (ha : freq .one (rows.map Prod.fst) = 0)
    (hb : freq .one (rows.map Prod.snd) = 0) :
    dot rows = 0 ∨ dot rows = 4 ∨ 6 ≤ dot rows := by
  induction rows with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    have hx : freq .one (ps.map Prod.fst) = 0 := by
      simp [freq] at ha
      exact ha.2
    have hy : freq .one (ps.map Prod.snd) = 0 := by
      simp [freq] at hb
      exact hb.2
    have h := ih hx hy
    cases x <;> cases y <;> simp [freq, dot, size] at ha hb ⊢ <;> omega

/-- The residual moments of two C11 fibres cannot coexist after six common
transversal rows. The argument applies regardless of the number or order
of the remaining rows. -/
theorem sixTransversalsImpossible (rows : List (Occupancy × Occupancy))
    (sumA : ((rows.map Prod.fst).map size).sum = 7)
    (sumB : ((rows.map Prod.snd).map size).sum = 7)
    (pairsA : ((rows.map Prod.fst).map internal).sum = 5)
    (pairsB : ((rows.map Prod.snd).map internal).sum = 5) :
    dot rows ≠ 5 := by
  have a := noSingletons _ sumA pairsA
  have b := noSingletons _ sumB pairsB
  have h := dotGap rows a b
  omega

#print axioms sixTransversalsImpossible

end MO460505.Cyclic11
