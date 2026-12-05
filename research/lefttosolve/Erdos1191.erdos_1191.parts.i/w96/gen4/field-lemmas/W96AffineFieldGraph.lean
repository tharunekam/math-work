import W96FieldPairs

/-! A certificate interface for lifted affine exponential graphs. The decoder
parameters are the inverse multiplier and the chosen nonnegative representative
of the shift. The marks may be arbitrary natural lifts of their coordinates. -/

namespace W96AffineFieldGraph

def code (inv shift x : ℕ) : ℕ := (x + shift) * inv

theorem code_pair (inv shift x y : ℕ) :
    code inv (2 * shift) (x + y) = code inv shift x + code inv shift y := by
  unfold code
  ring

/-- A checked period suffices here, including for an incomplete graph. -/
theorem pow_mod_period {K : Type*} [Monoid K] (g : K) {period : ℕ}
    (one : g ^ period = 1) (x : ℕ) : g ^ (x % period) = g ^ x := by
  calc
    g ^ (x % period) = g ^ (x % period) * (g ^ period) ^ (x / period) := by simp [one]
    _ = g ^ (x % period + period * (x / period)) := by rw [pow_add, pow_mul]
    _ = g ^ x := by rw [Nat.mod_add_div]

/-- The two executable decoders used by the exceptional-pair check. -/
theorem pair_decoders {p period inv shift : ℕ} (g : ZMod p) (one : g ^ period = 1)
    {x y : ℕ}
    (gx : (code inv shift x : ZMod p) = g ^ (code inv shift x % period))
    (gy : (code inv shift y : ZMod p) = g ^ (code inv shift y % period)) :
    (code inv (2 * shift) (x + y) : ZMod p) =
      (code inv shift x : ZMod p) + (code inv shift y : ZMod p) ∧
    g ^ (code inv (2 * shift) (x + y) % period) =
      (code inv shift x : ZMod p) * (code inv shift y : ZMod p) := by
  constructor
  · rw [code_pair, Nat.cast_add]
  · rw [pow_mod_period g one, code_pair, pow_add]
    exact congrArg₂ (· * ·) (gx.trans (pow_mod_period g one _)).symm
      (gy.trans (pow_mod_period g one _)).symm

/-- A lookup into the lift table makes injectivity a check on individual marks. -/
theorem sidon_regular {p period inv shift : ℕ} [Fact p.Prime] (g : ZMod p)
    (one : g ^ period = 1) (S : Set ℕ) (lift : ℕ → ℕ)
    (graph : ∀ x ∈ S, (code inv shift x : ZMod p) = g ^ (code inv shift x % period))
    (lookup : ∀ x ∈ S, lift (code inv shift x : ZMod p).val = x + 1) : IsSidon S := by
  refine W96FieldPairs.sidon_of_sum_product_decoders S
    (fun x => (code inv shift x : ZMod p)) (fun t => (code inv (2 * shift) t : ZMod p))
    (fun t => g ^ (code inv (2 * shift) t % period)) ?_ ?_ ?_
  · intro x hx y hy equal
    have h : x + 1 = y + 1 :=
      (lookup x hx).symm.trans ((congrArg (fun z : ZMod p => lift z.val) equal).trans (lookup y hy))
    exact Nat.add_right_cancel h
  · intro x hx y hy
    exact (pair_decoders g one (graph x hx) (graph y hy)).1
  · intro x hx y hy
    exact (pair_decoders g one (graph x hx) (graph y hy)).2

/-- An interval check admits independently reduced leaves and a balanced proof of coverage. -/
def BlockTrue (P : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → P i = true

theorem block_of_all (P : ℕ → Bool) (lo len : ℕ)
    (checked : (List.range len).all (fun j => P (lo + j)) = true) :
    BlockTrue P lo (lo + len) := by
  intro i low high
  have mem : i - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checked (i - lo) mem
  have add : lo + (i - lo) = i := by omega
  simpa only [add] using h

theorem join_blocks {P : ℕ → Bool} {lo mid hi : ℕ}
    (left : BlockTrue P lo mid) (right : BlockTrue P mid hi) : BlockTrue P lo hi := by
  intro i low high
  by_cases before : i < mid
  · exact left i low before
  · exact right i (by omega) high

def stepOK (p : ℕ) (g : ZMod p) (table : ℕ → ℕ) (i : ℕ) : Bool :=
  decide ((table (i + 1) : ZMod p) = (table i : ZMod p) * g)

def rowOK (p period inv shift : ℕ) (table lift mark : ℕ → ℕ) (i : ℕ) : Bool :=
  let x := mark i
  let d := code inv shift x
  decide ((d : ZMod p) = (table (d % period) : ZMod p)) &&
    decide (lift (d : ZMod p).val = x + 1)

/-- The certificate checks the power table once. Regular marks require two
lookups each. The resulting list predicate feeds the exceptional-pair gluing theorem. -/
theorem decoders_checked_rows {p period inv shift count : ℕ} [Fact p.Prime]
    (g : ZMod p) (table lift mark : ℕ → ℕ) (positive : 0 < period)
    (first : (table 0 : ZMod p) = 1) (last : (table period : ZMod p) = 1)
    (steps : BlockTrue (stepOK p g table) 0 period)
    (rows : BlockTrue (rowOK p period inv shift table lift mark) 0 count) :
    g ^ period = 1 ∧
      (∀ d : ℕ, (table (d % period) : ZMod p) = g ^ (d % period)) ∧
      (∀ x ∈ (List.range count).map mark,
        (code inv shift x : ZMod p) = g ^ (code inv shift x % period)) ∧
      (∀ x ∈ (List.range count).map mark, lift (code inv shift x : ZMod p).val = x + 1) := by
  have powers (i : ℕ) (hi : i ≤ period) : (table i : ZMod p) = g ^ i := by
    induction i with
    | zero => simpa using first
    | succ j ih =>
      have step : (table (j + 1) : ZMod p) = (table j : ZMod p) * g :=
        of_decide_eq_true (steps j (Nat.zero_le _) (by omega))
      exact step.trans (by rw [ih (by omega), pow_succ])
  have periodOne := (powers period le_rfl).symm.trans last
  have checked {x : ℕ} (hx : x ∈ (List.range count).map mark) :
      (code inv shift x : ZMod p) = (table (code inv shift x % period) : ZMod p) ∧
      lift (code inv shift x : ZMod p).val = x + 1 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have h := rows i (Nat.zero_le _) (List.mem_range.mp hi)
    simpa [rowOK] using h
  refine ⟨periodOne, fun d => powers _ (Nat.mod_lt d positive).le, ?_, ?_⟩
  · intro x hx
    exact (checked hx).1.trans (powers _ (Nat.mod_lt _ positive).le)
  · intro x hx
    exact (checked hx).2

theorem sidon_checked_rows {p period inv shift count : ℕ} [Fact p.Prime]
    (g : ZMod p) (table lift mark : ℕ → ℕ) (positive : 0 < period)
    (first : (table 0 : ZMod p) = 1) (last : (table period : ZMod p) = 1)
    (steps : BlockTrue (stepOK p g table) 0 period)
    (rows : BlockTrue (rowOK p period inv shift table lift mark) 0 count) :
    IsSidon {x : ℕ | x ∈ (List.range count).map mark} := by
  obtain ⟨periodOne, _, graph, lookup⟩ :=
    decoders_checked_rows g table lift mark positive first last steps rows
  exact sidon_regular (inv := inv) (shift := shift) g periodOne _ lift graph lookup

/-- Packed lookup in fixed-size blocks. Each input natural stores consecutive
unsigned fields with index zero in the least significant bits. -/
def packedGet (blocks : Array ℕ) (width perBlock i : ℕ) : ℕ :=
  (blocks[i / perBlock]! >>> (width * (i % perBlock))) % 2 ^ width

/-- Each input row supplies an index in either the regular or exceptional list. -/
def ownerOK (nr ne : ℕ) (input regular exceptional owner : ℕ → ℕ) (i : ℕ) : Bool :=
  let j := owner i
  if j < nr then decide (input i = regular j)
  else decide (j - nr < ne ∧ input i = exceptional (j - nr))

theorem cover_of_owner {n nr ne : ℕ} (input regular exceptional owner : ℕ → ℕ)
    (checked : BlockTrue (ownerOK nr ne input regular exceptional owner) 0 n)
    {x : ℕ} (hx : x ∈ (List.range n).map input) :
    x ∈ (List.range nr).map regular ∨ x ∈ (List.range ne).map exceptional := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have h := checked i (Nat.zero_le _) (List.mem_range.mp hi)
  by_cases small : owner i < nr
  · have same : input i = regular (owner i) := by simpa [ownerOK, small] using h
    exact Or.inl (List.mem_map.mpr ⟨_, List.mem_range.mpr small, same.symm⟩)
  · have both : owner i - nr < ne ∧ input i = exceptional (owner i - nr) := by
      simpa [ownerOK, small] using h
    exact Or.inr (List.mem_map.mpr ⟨_, List.mem_range.mpr both.1, both.2.symm⟩)

end W96AffineFieldGraph
