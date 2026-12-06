import Mathlib

/-! Enlargement of the phase-count table for the two mod-three cell colorings
in the consecutive oblong problem. A table index is the pair of exponents of
the two negative cube roots contributed by one nonzero tile. The difference
of the exponents is fixed by a tile's height, orientation and starting row. -/

namespace W101.DiagonalCounts

abbrev Phase := Fin 3
abbrev Counts := Phase → ℕ
abbrev Table := Phase → Phase → ℕ

def row (T : Table) (i : Phase) : ℕ := T i 0 + T i 1 + T i 2
def col (T : Table) (j : Phase) : ℕ := T 0 j + T 1 j + T 2 j

def diff (T : Table) (d : Phase) : ℕ :=
  if d = 0 then T 0 0 + T 1 1 + T 2 2
  else if d = 1 then T 0 1 + T 1 2 + T 2 0
  else T 0 2 + T 1 0 + T 2 1

def extend (T : Table) (n : ℕ) : Table := fun i j => T i j + if i = j then n else 0

private theorem row_extend (T : Table) (n : ℕ) (i : Phase) :
    row (extend T n) i = row T i + n := by
  fin_cases i <;> simp [row, extend] <;> omega

private theorem col_extend (T : Table) (n : ℕ) (i : Phase) :
    col (extend T n) i = col T i + n := by
  fin_cases i <;> simp [col, extend] <;> omega

private theorem diff_extend (T : Table) (n : ℕ) (d : Phase) :
    diff T d ≤ diff (extend T n) d := by
  fin_cases d <;> simp [diff, extend] <;> omega

def feasible (r c seen : Counts) : Prop :=
  ∃ T : Table, (∀ i, row T i = r i) ∧ (∀ i, col T i = c i) ∧
    ∀ d, seen d ≤ diff T d

theorem add_uniform {r c seen : Counts} (h : feasible r c seen) (n : ℕ) :
    feasible (fun i => r i + n) (fun i => c i + n) seen := by
  obtain ⟨T, hr, hc, hd⟩ := h
  exact ⟨extend T n, fun i => (row_extend T n i).trans (congrArg (· + n) (hr i)),
    fun i => (col_extend T n i).trans (congrArg (· + n) (hc i)),
    fun d => (hd d).trans (diff_extend T n d)⟩

/-- When the board character is a root, one phase occurs once fewer. -/
def margin (m : ℕ) (root : Option Phase) (i : Phase) : ℕ :=
  match root with
  | none => m/3
  | some j => if i = j then (m+1)/3 - 1 else (m+1)/3

def residue (root : Option Phase) : ℕ := if root.isSome then 2 else 0

private theorem margin_extend {m : ℕ} (root : Option Phase) (h : m%3 = residue root)
    (n : ℕ) (i : Phase) : margin (m+3*n) root i = margin m root i + n := by
  cases root with
  | none =>
    simp only [margin]
    omega
  | some j =>
    have hm : m%3 = 2 := by simpa [residue] using h
    by_cases hij : i=j <;> simp [margin,hij] <;> omega

/-- Testing the largest possible admissible tile count cannot discard a smaller
admissible physical inventory. The area and remaining height may bound that count. -/
theorem upper_count {a b : ℕ} (r c : Option Phase) (seen : Counts) (hab : a ≤ b)
    (ha : a%3 = residue r) (hb : b%3 = residue r) (hc : a%3 = residue c)
    (h : feasible (margin a r) (margin a c) seen) :
    feasible (margin b r) (margin b c) seen := by
  have eq : b = a + 3*((b-a)/3) := by omega
  have er : margin b r = fun i => margin a r i + (b-a)/3 := by
    funext i
    conv_lhs => rw [eq]
    exact margin_extend r ha _ i
  have ec : margin b c = fun i => margin a c i + (b-a)/3 := by
    funext i
    conv_lhs => rw [eq]
    exact margin_extend c hc _ i
  rw [er, ec]
  exact add_uniform h _

end W101.DiagonalCounts

#print axioms W101.DiagonalCounts.upper_count
