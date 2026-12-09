module

public import Init.Omega
public import Init.Classical
public import Init.Data.Nat.Lemmas
public import Init.RCases
public import Init.ByCases

/-! An involution on pairs of gap labels with a fixed offset in a consistent endpoint code. -/

@[expose] public section

namespace EndpointGapInvolution

/-- The consistency premise of the registered Erdős 1191(i) endpoint reduction. -/
def Consistent (b : Nat → Nat) : Prop :=
  ∀ i j x y : Nat, 0 < i → 0 < j → 0 < b i → 0 < b j →
    (x = b i ∨ x = b i + i) → (y = b j ∨ y = b j + j) →
    x < y → b (y - x) = x

/-- A mark at either end of a represented positive difference. -/
def Mark (b : Nat → Nat) (x : Nat) : Prop :=
  ∃ i, 0 < i ∧ 0 < b i ∧ (x = b i ∨ x = b i + i)

theorem lowerMark {b : Nat → Nat} {d : Nat} (hd : 0 < d) (hb : 0 < b d) :
    Mark b (b d) := ⟨d, hd, hb, Or.inl rfl⟩

theorem upperMark {b : Nat → Nat} {d : Nat} (hd : 0 < d) (hb : 0 < b d) :
    Mark b (b d + d) := ⟨d, hd, hb, Or.inr rfl⟩

theorem difference {b : Nat → Nat} (code : Consistent b) {x y : Nat}
    (hx : Mark b x) (hy : Mark b y) (lt : x < y) : b (y - x) = x := by
  obtain ⟨i, hi, bi, xi⟩ := hx
  obtain ⟨j, hj, bj, yj⟩ := hy
  exact code i j x y hi hj bi bj xi yj lt

/-- A cutoff for the lower marks of gaps of length at most h. -/
def cutoff (b : Nat → Nat) : Nat → Nat
  | 0 => b 0
  | h+1 => max (cutoff b h) (b (h+1))

theorem le_cutoff (b : Nat → Nat) {j h : Nat} (le : j ≤ h) : b j ≤ cutoff b h := by
  induction h with
  | zero =>
    have eq : j = 0 := by omega
    subst j
    exact Nat.le_refl _
  | succ h ih =>
    by_cases eq : j = h+1
    · subst j; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- Both cells are represented and their lower marks exceed all small-gap lower marks. -/
def Remote (b : Nat → Nat) (h d : Nat) : Prop :=
  0 < d ∧ cutoff b h < b d ∧ cutoff b h < b (d+h)

/-- The other pair of parallel gaps in the four endpoints. The subtraction of h in the
decreasing case converts the distance of the lower marks to the shorter cross-gap. -/
def flip (b : Nat → Nat) (h d : Nat) : Nat :=
  if b d < b (d+h) then b (d+h) - b d else b d - b (d+h) - h

theorem separated {b : Nat → Nat} (code : Consistent b) {d h : Nat}
    (hh : 0 < h) (remote : Remote b h d) :
    b d + h < b (d+h) ∨ b (d+h) + h < b d := by
  obtain ⟨hd, far, farther⟩ := remote
  have lb := lowerMark hd (by omega : 0 < b d)
  have rb := lowerMark (by omega : 0 < d+h) (by omega : 0 < b (d+h))
  have lu := upperMark hd (by omega : 0 < b d)
  have ru := upperMark (by omega : 0 < d+h) (by omega : 0 < b (d+h))
  by_cases rise : b d < b (d+h)
  · left
    have crossed := difference code lb rb rise
    apply Classical.byContradiction
    intro small
    have cap := le_cutoff b (h := h) (show b (d+h) - b d ≤ h by omega)
    omega
  · by_cases same : b d = b (d+h)
    · have crossed := difference code lu ru (by omega)
      have ix : (b (d+h) + (d+h)) - (b d + d) = h := by omega
      rw [ix] at crossed
      have cap := le_cutoff b (Nat.le_refl h)
      omega
    · right
      have crossed := difference code rb lb (by omega)
      apply Classical.byContradiction
      intro small
      have cap := le_cutoff b (h := h) (show b d - b (d+h) ≤ h by omega)
      omega

/-- Exchanging the two pairs of gaps preserves the offset and is its own inverse. -/
theorem exchange {b : Nat → Nat} (code : Consistent b) {d h : Nat}
    (hh : 0 < h) (remote : Remote b h d) :
    Remote b h (flip b h d) ∧ flip b h (flip b h d) = d := by
  have sep := separated code hh remote
  obtain ⟨hd, far, farther⟩ := remote
  have lb := lowerMark hd (by omega : 0 < b d)
  have rb := lowerMark (by omega : 0 < d+h) (by omega : 0 < b (d+h))
  have lu := upperMark hd (by omega : 0 < b d)
  have ru := upperMark (by omega : 0 < d+h) (by omega : 0 < b (d+h))
  rcases sep with rise | fall
  · let u := b (d+h) - b d
    have short : b u = b d := difference code lb rb (by omega)
    have long := difference code lu ru (by omega)
    have index : (b (d+h) + (d+h)) - (b d + d) = u+h := by dsimp [u]; omega
    rw [index] at long
    have start : flip b h d = u := if_pos (by omega : b d < b (d+h))
    rw [start]
    refine ⟨⟨by dsimp [u]; omega, by omega, by omega⟩, ?_⟩
    simp only [flip, if_pos (by omega : b u < b (u+h))]
    omega
  · let u := b d - b (d+h) - h
    have short := difference code ru lu (by omega)
    have index : (b d + d) - (b (d+h) + (d+h)) = u := by dsimp [u]; omega
    rw [index] at short
    have long := difference code rb lb (by omega)
    have index' : b d - b (d+h) = u+h := by dsimp [u]; omega
    rw [index'] at long
    have start : flip b h d = u := if_neg (by omega : ¬ b d < b (d+h))
    rw [start]
    refine ⟨⟨by dsimp [u]; omega, by omega, by omega⟩, ?_⟩
    simp only [flip, if_neg (by omega : ¬ b u < b (u+h))]
    omega

theorem injective_on_remote {b : Nat → Nat} (code : Consistent b) {h d e : Nat}
    (hh : 0 < h) (hd : Remote b h d) (he : Remote b h e)
    (same : flip b h d = flip b h e) : d = e := by
  calc d = flip b h (flip b h d) := (exchange code hh hd).2.symm
       _ = flip b h (flip b h e) := congrArg (flip b h) same
       _ = e := (exchange code hh he).2

private theorem fixed_midpoint_order_impossible {b : Nat → Nat} (hb : Consistent b)
    {i j k l : Nat} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hbi : 0 < b i) (hbj : 0 < b j) (hbk : 0 < b k) (hbl : 0 < b l)
    (hcenter₁ : b i + i = b k) (hcenter₂ : b j + j = b l)
    (hcenter : b k = b l) (hspan : k + j = l + i) (hlt : i < j) : False := by
  have left := hb j i (b j) (b i) hj hi hbj hbi (Or.inl rfl) (Or.inl rfl) (by omega)
  have right := hb k l (b k + k) (b l + l) hk hl hbk hbl
    (Or.inr rfl) (Or.inr rfl) (by omega)
  have gap : b i - b j = (b l + l) - (b k + k) := by omega
  rw [gap, right] at left
  omega

private theorem fixed_midpoint_equal_spans {b : Nat → Nat} (hb : Consistent b)
    {i j k l : Nat} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hbi : 0 < b i) (hbj : 0 < b j) (hbk : 0 < b k) (hbl : 0 < b l)
    (hcenter₁ : b i + i = b k) (hcenter₂ : b j + j = b l)
    (hcenter : b k = b l) (hspan : k + j = l + i) : i = j := by
  have forward := fixed_midpoint_order_impossible hb hi hj hk hl hbi hbj hbk hbl
    hcenter₁ hcenter₂ hcenter hspan
  have backward := fixed_midpoint_order_impossible hb hj hi hl hk hbj hbi hbl hbk
    hcenter₂ hcenter₁ hcenter.symm hspan.symm
  exact Nat.le_antisymm (Nat.le_of_not_gt backward) (Nat.le_of_not_gt forward)

/-- Equal middle endpoints of two rising fixed points determine the same gap label. -/
theorem rising_fixed_midpoint_inj {b : Nat → Nat} (hb : Consistent b) {d e h : Nat}
    (hd : 0 < d) (he : 0 < e) (hbd : 0 < b d) (hbe : 0 < b e)
    (hfixd : b (d + h) = b d + d) (hfixe : b (e + h) = b e + e)
    (hmid : b d + d = b e + e) : d = e := by
  exact fixed_midpoint_equal_spans hb hd he (by omega : 0 < d + h) (by omega : 0 < e + h)
    hbd hbe (by omega) (by omega) hfixd.symm hfixe.symm (by omega) (by omega)

/-- Equal middle endpoints of two falling fixed points determine the same gap label. -/
theorem falling_fixed_midpoint_inj {b : Nat → Nat} (hb : Consistent b) {d e h : Nat}
    (hd : 0 < d) (he : 0 < e) (hbd : 0 < b (d + h)) (hbe : 0 < b (e + h))
    (hfixd : b d = b (d + h) + (d + h)) (hfixe : b e = b (e + h) + (e + h))
    (hmid : b d = b e) : d = e := by
  have eq := fixed_midpoint_equal_spans hb (by omega : 0 < d + h) (by omega : 0 < e + h)
    hd he hbd hbe (by omega) (by omega) hfixd.symm hfixe.symm hmid (by omega)
  omega

/-- Fixed labels give three consecutive endpoints, with either gap coming first. -/
theorem fixed_iff {b : Nat → Nat} (code : Consistent b) {d h : Nat}
    (hh : 0 < h) (remote : Remote b h d) : flip b h d = d ↔
      b (d+h) = b d + d ∨ b d = b (d+h) + (d+h) := by
  have sep := separated code hh remote
  have pos := remote.1
  rcases sep with rise | fall
  · rw [flip, if_pos (by omega : b d < b (d+h))]
    omega
  · rw [flip, if_neg (by omega : ¬ b d < b (d+h))]
    omega

/-- Each middle mark carries at most one fixed label in each orientation. -/
def fixedKey (b : Nat → Nat) (h d : Nat) : Bool × Nat :=
  if b d < b (d+h) then (true, b (d+h)) else (false, b d)

theorem fixedKey_injective {b : Nat → Nat} (code : Consistent b) {d e h : Nat}
    (hh : 0 < h) (rd : Remote b h d) (re : Remote b h e)
    (fd : flip b h d = d) (fe : flip b h e = e)
    (same : fixedKey b h d = fixedKey b h e) : d = e := by
  have vd := (fixed_iff code hh rd).mp fd
  have ve := (fixed_iff code hh re).mp fe
  obtain ⟨hd, bd, bdh⟩ := rd
  obtain ⟨he, be, beh⟩ := re
  by_cases lowd : b d < b (d+h) <;> by_cases lowe : b e < b (e+h)
  · simp [fixedKey, lowd, lowe] at same
    exact rising_fixed_midpoint_inj (h := h) code hd he (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp [fixedKey, lowd, lowe] at same
  · simp [fixedKey, lowd, lowe] at same
  · simp [fixedKey, lowd, lowe] at same
    exact falling_fixed_midpoint_inj (h := h) code hd he (by omega) (by omega) (by omega) (by omega) same

private theorem marked_outer_left_not_lt {b : Nat → Nat} (code : Consistent b)
    {a c u v : Nat} (ha : Mark b a) (hc : Mark b c) (hu : Mark b u) (hv : Mark b v)
    (huv : u < v) (same : a + c = u + v) (hlt : a < u) : False := by
  have left := difference code ha hu hlt
  have right := difference code hv hc (by omega : v < c)
  have gap : u - a = c - v := by omega
  rw [gap, right] at left
  omega

/-- Two increasing pairs of marks with equal sums have the same two endpoints. -/
theorem marked_outer_pair_eq_of_sum_eq {b : Nat → Nat} (code : Consistent b)
    {a c u v : Nat} (ha : Mark b a) (hc : Mark b c) (hu : Mark b u) (hv : Mark b v)
    (hac : a < c) (huv : u < v) (same : a + c = u + v) : a = u ∧ c = v := by
  have lower : a = u := Nat.le_antisymm
    (Nat.le_of_not_gt (marked_outer_left_not_lt code hu hv ha hc hac same.symm))
    (Nat.le_of_not_gt (marked_outer_left_not_lt code ha hc hu hv huv same))
  exact ⟨lower, by omega⟩

/-- A falling middle cannot be the rising middle shifted upwards by the common offset. -/
theorem fixed_cross_midpoint_ne {b : Nat → Nat} (code : Consistent b) {d e h : Nat}
    (hd : 0 < d) (he : 0 < e) (hbd : 0 < b d) (hbe : 0 < b (e + h))
    (rise : b (d + h) = b d + d) (fall : b e = b (e + h) + (e + h)) :
    b e ≠ (b d + d) + h := by
  intro shifted
  have outer := marked_outer_pair_eq_of_sum_eq code
    (lowerMark hd hbd) (upperMark (by omega : 0 < d + h) (by omega : 0 < b (d + h)))
    (lowerMark (by omega : 0 < e + h) hbe) (upperMark he (by omega : 0 < b e))
    (by omega) (by omega) (by omega)
  have equal : d = e := by omega
  subst e
  omega

end EndpointGapInvolution
