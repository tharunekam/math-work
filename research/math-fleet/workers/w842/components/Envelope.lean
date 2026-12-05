import Std

namespace EricksonInterior

/-- The least missing odd prime, the product of earlier odd primes, and the
strict gap threshold in the uniform triangle construction. -/
structure SieveRow where
  prime : Nat
  stride : Nat
  threshold : Nat
deriving DecidableEq

def rows : List SieveRow :=
  [⟨3, 1, 108⟩, ⟨5, 3, 700⟩, ⟨7, 15, 2548⟩, ⟨11, 105, 9196⟩,
   ⟨13, 1155, 16900⟩, ⟨17, 15015, 35836⟩, ⟨19, 255255, 218044⟩,
   ⟨23, 4849845, 2223916⟩]

def gaps (s : SieveRow) : List Nat :=
  ((List.range ((s.threshold - 1) / s.stride + 1)).map (s.stride * ·)).filter
    fun g => decide (0 < g ∧ 2 ∣ g ∧ ¬s.prime ∣ g)

/-- Each small integer which does not divide the gap gives an upper bound on
the total number of colors, by the registered divisor condition. -/
def divisorCap (g initial : Nat) : List Nat → Nat
  | [] => initial
  | a :: rest =>
    if 2 ≤ a ∧ ¬a ∣ g then min (a * (g+1)) (divisorCap g initial rest)
    else divisorCap g initial rest

def lastColor (s : SieveRow) (g : Nat) : Nat :=
  divisorCap g ((g+1)^2) (List.range (s.prime+1))

def firstColor (g : Nat) : Nat := max 11 (2*g+3)

theorem mem_gaps {s : SieveRow} {g : Nat} (stridePos : 0 < s.stride)
    (below : g < s.threshold) (multiple : s.stride ∣ g) (positive : 0 < g)
    (even : 2 ∣ g) (miss : ¬s.prime ∣ g) : g ∈ gaps s := by
  obtain ⟨k,hk⟩ := multiple
  have hkBound : k ≤ (s.threshold - 1) / s.stride := by
    apply (Nat.le_div_iff_mul_le stridePos).2
    rw [Nat.mul_comm k s.stride, ← hk]
    omega
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), hk.symm⟩,
    decide_eq_true ⟨positive,even,miss⟩⟩

private theorem cap_sound {g c initial : Nat} (start : c ≤ initial)
    (fits : ∀ a, 2 ≤ a → a*(g+1) ≤ c-1 → a ∣ g) :
    ∀ keys : List Nat, c ≤ divisorCap g initial keys := by
  intro keys
  induction keys with
  | nil => exact start
  | cons a rest ih =>
    simp only [divisorCap]
    split
    next h =>
      have hb : ¬a*(g+1) ≤ c-1 := fun t => h.2 (fits a h.1 t)
      exact Nat.le_min.mpr ⟨by omega, ih⟩
    next => exact ih

theorem registered_color_range {s : SieveRow} {c m g : Nat}
    (gap : g = c-m) (below : m < c) (large : 10 < c) (interior : c+2 < 2*m)
    (square : c ≤ (g+1)^2) (fits : ∀ a, 2 ≤ a → a*(g+1) ≤ c-1 → a ∣ g) :
    firstColor g ≤ c ∧ c ≤ lastColor s g := by
  exact ⟨Nat.max_le.mpr ⟨by omega,by omega⟩,cap_sound square fits _⟩

set_option maxRecDepth 100000 in
theorem checked_bounds :
    (rows.all fun s => (gaps s).all fun g =>
      decide (g ≤ 30030 ∧ lastColor s g ≤ 120124)) = true := by decide +kernel

theorem residual_bounds {s : SieveRow} {g c : Nat} (member : s ∈ rows)
    (gapMember : g ∈ gaps s) (within : c ≤ lastColor s g) : g ≤ 30030 ∧ c ≤ 120124 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked_bounds s member) g gapMember
  have limits : g ≤ 30030 ∧ lastColor s g ≤ 120124 := of_decide_eq_true h
  exact ⟨limits.1,Nat.le_trans within limits.2⟩

def pairCount (s : SieveRow) : Nat :=
  ((gaps s).map fun g => lastColor s g + 1 - firstColor g).sum

set_option maxRecDepth 100000 in
theorem fallback_counts :
    (rows.map (fun s => (gaps s).length)).sum = 249 ∧
    (rows.map (fun s => ((gaps s).filter (fun g => firstColor g ≤ lastColor s g)).length)).sum = 248 ∧
    (rows.map pairCount).sum = 1526811 := by decide +kernel

end EricksonInterior
