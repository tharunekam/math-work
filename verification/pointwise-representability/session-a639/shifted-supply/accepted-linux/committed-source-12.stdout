import lemmas.SunParitySieveCount
import lemmas.SunThreeColumnsA639

/-!
# Repeated periods for the fixed-input Sun sieve

This is a conditional counting theorem. A separate row sieve must supply
R distinct local indices at each translated window, for the specified
predicate on the residual. The windows need not use the same indices.

The construction combines the prime-order sieve of sess-20261208-1450-91c7b2,
the scaled offset injection of sess-20261208-0538-137e and the uniform
prime-three columns of sess-20261210-0037-a639. Repeated-window bounds and
the rectangular injection: sess-20261210-0100-a62e.
-/

namespace SunRepeatedPeriodsA62e

open SunThreeColumnsA639

/-- Select the first R entries; the list need not have length exactly R. -/
theorem pick {P : Nat → Prop} {R : Nat}
    (h : ∃ xs : List Nat, xs.Nodup ∧ R ≤ xs.length ∧ ∀ x ∈ xs, P x) :
    ∃ f : Fin R → Nat, (∀ i j, f i = f j → i = j) ∧ ∀ i, P (f i) := by
  obtain ⟨xs, hn, hlen, hp⟩ := h
  have bound (i : Fin R) : i.val < xs.length := Nat.lt_of_lt_of_le i.isLt hlen
  refine ⟨fun i => xs[i.val]'(bound i), ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact (List.getElem_inj (i := i.val) (j := j.val)
      (h₀ := bound i) (h₁ := bound j) hn).mp hij
  · intro i
    exact hp _ (List.mem_iff_getElem.mpr ⟨i.val, bound i, rfl⟩)

/-- The same column works in every block of nine. -/
theorem translated_column {n β d : Nat} (hd : d ∈ columns n β)
    (j α b : Nat) (hb : 2 ≤ b)
    (fit : α * 9 ^ b + β * 25 ^ (9 * j + d) ≤ n) :
    let r := n - (α * 9 ^ b + β * 25 ^ (9 * j + d))
    ¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r) := by
  have hp : 25 ^ (9 * j) % 27 = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod, show 25 ^ 9 % 27 = 1 by decide, Nat.one_pow]
  have he : (β * 25 ^ (9 * j + d)) % 27 = (β * 25 ^ d) % 27 := by
    rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_mod, Nat.mul_mod β, hp, Nat.mul_one,
      Nat.mod_mod, ← Nat.mul_mod]
  have hc : clears (residue (n % 27) β d) = true := (List.mem_filter.mp hd).2
  have heq : residue (n % 27) β (9 * j + d) = residue (n % 27) β d := by
    unfold residue
    rw [he]
  rw [← heq, ← residual_mod n α β b (9 * j + d) hb fit] at hc
  have hs := of_decide_eq_true hc
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27),
    Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)] at hs
  simpa only [Nat.dvd_iff_mod_eq_zero] using hs

/-- Recover a block and its position, including at the two endpoints. -/
theorem split_block {M a b i j : Nat} (ha : a < M) (hb : b < M)
    (h : a + M * i = b + M * j) : i = j ∧ a = b := by
  have he := congrArg (fun n : Nat => n % M) h
  change (a + M * i) % M = (b + M * j) % M at he
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb] at he
  subst b
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) (Nat.add_left_cancel h), rfl⟩

/-- Required per-column information, before taking any product of windows.
The row index is local; s is the actual start of its block. -/
def RowSupply (M R n α β : Nat) (P : Nat → Prop) : Prop :=
  ∀ s d : Nat, ∃ xs : List Nat, xs.Nodup ∧ R ≤ xs.length ∧
    ∀ x ∈ xs, x < M ∧ (α * 9 ^ (x + s) + β * 25 ^ d ≤ n →
      P (n - α * 9 ^ (x + s) - β * 25 ^ d))

/-- A distinct residual for every pair of blocks, selected column and row. -/
def Family (n M t J R α β : Nat) (P : Nat → Prop) : Prop :=
  ∃ F : (Fin t × Fin J × Fin (if n % 3 = 1 then 2 else 9) × Fin R) → Nat,
    (∀ x y, F x = F y → x = y) ∧ ∀ x,
      0 < F x ∧ F x % 4 = 1 ∧ (¬ 3 ∣ F x ∨ (9 ∣ F x ∧ ¬ 27 ∣ F x)) ∧ P (F x) ∧
      ∃ b d : Nat, t + 1 ≤ b ∧ b ≤ (M + 1) * t ∧ d < 9 * J ∧
        n = F x + α * 9 ^ b + β * 25 ^ d

/-- Any rectangle compatible with the separation modulus and size bound. -/
theorem rectangle {n M t J R α β k : Nat} {P : Nat → Prop}
    (ht : 1 ≤ t) (shape : (α = 4 ∧ β = 4) ∨ (α = 4 ∧ β = 1) ∨ (α = 1 ∧ β = 1))
    (hc : (1 + α + β) % 4 = n % 4)
    (size : 8 * 9 ^ ((M + 1) * t) < n)
    (height : 25 ^ (9 * J) ≤ 9 ^ ((M + 1) * t))
    (sep : k + 1 ≤ 2 * (t + 1)) (width : 9 * J ≤ 3 ^ k)
    (rows : RowSupply M R n α β P) :
    Family n M t J R α β P := by
  have hb : β = 1 ∨ β = 4 := by rcases shape with h | h | h <;> omega
  have coef : α + β ≤ 8 := by rcases shape with h | h | h <;> omega
  let C := if n % 3 = 1 then 2 else 9
  have col : ∃ xs : List Nat, xs.Nodup ∧ C ≤ xs.length ∧ ∀ d ∈ xs, d ∈ columns n β :=
    ⟨columns n β, columns_nodup _ _, by rw [columns_length n β hb]; exact Nat.le_refl C, fun _ h => h⟩
  obtain ⟨u, uinj, ugood⟩ := pick col
  have ub (z : Fin C) : u z < 9 := column_lt (ugood z)
  let f (s d : Nat) := Classical.choose (pick (rows s d))
  have facts (s d : Nat) := Classical.choose_spec (pick (rows s d))
  let start (i : Fin t) := t + 1 + M * i.val
  let colNum (j : Fin J) (z : Fin C) := 9 * j.val + u z
  let X := Fin t × Fin J × Fin C × Fin R
  let d (x : X) := colNum x.2.1 x.2.2.1
  let localRow (x : X) := f (start x.1) (d x) x.2.2.2
  let b (x : X) := localRow x + start x.1
  let F (x : X) := n - (α * 9 ^ b x + β * 25 ^ d x)
  have small (x : X) : localRow x < M := ((facts _ _).2 x.2.2.2).1
  have bd (x : X) : t + 1 ≤ b x ∧ b x ≤ (M + 1) * t := by
    have bound := Nat.mul_le_mul_left M x.1.isLt
    rw [Nat.mul_succ] at bound
    have := small x
    dsimp only [b, start]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have dd (x : X) : d x < 9 * J := by
    have := ub x.2.2.1
    have := x.2.1.isLt
    dsimp only [d, colNum]
    omega
  have fit (x : X) : α * 9 ^ b x + β * 25 ^ d x < n := by
    have h9 := Nat.pow_le_pow_right (by decide : 0 < 9) (bd x).2
    have h25 := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 25) (Nat.le_of_lt (dd x))) height
    have hsum := Nat.add_le_add (Nat.mul_le_mul_left α h9) (Nat.mul_le_mul_left β h25)
    rw [← Nat.add_mul] at hsum
    exact Nat.lt_of_le_of_lt (Nat.le_trans hsum (Nat.mul_le_mul_right _ coef)) size
  have eqn (x : X) : n = F x + α * 9 ^ b x + β * 25 ^ d x := by
    have := fit x
    dsimp only [F]
    omega
  refine ⟨F, ?_, ?_⟩
  · rintro ⟨i,j,z,w⟩ ⟨i',j',z',w'⟩ he
    let x : X := (i,j,z,w)
    let y : X := (i',j',z',w')
    have off : α * 9 ^ b x + β * 25 ^ d x = α * 9 ^ b y + β * 25 ^ d y := by
      have hx := eqn x
      have hy := eqn y
      change F x = F y at he
      omega
    obtain ⟨be,de⟩ := SunParitySieve.scaled_injective (k := k) shape
      (by have := (bd x).1; omega) (by have := (bd y).1; omega)
      (Nat.lt_of_lt_of_le (dd x) width) (Nat.lt_of_lt_of_le (dd y) width) off
    have de' : u z + 9 * j.val = u z' + 9 * j'.val := by
      change 9 * j.val + u z = 9 * j'.val + u z' at de
      omega
    obtain ⟨hj,hz⟩ := split_block (ub z) (ub z') de'
    have be' : localRow x + M * i.val = localRow y + M * i'.val := by
      change localRow x + (t + 1 + M * i.val) = localRow y + (t + 1 + M * i'.val) at be
      omega
    obtain ⟨hi, hw⟩ := split_block (small x) (small y) be'
    have ei : i = i' := Fin.ext hi
    have ej : j = j' := Fin.ext hj
    have ez : z = z' := uinj z z' hz
    dsimp only [localRow, x, y, d] at hw
    subst i'
    subst j'
    subst z'
    have ew : w = w' := (facts (start i) (colNum j z)).1 w w' hw
    subst w'
    rfl
  · intro x
    have fits := fit x
    have pos : 0 < F x := by dsimp only [F]; omega
    have mod4 : F x % 4 = 1 := by
      have p9 : 9 ^ b x % 4 = 1 := by
        rw [Nat.pow_mod, show 9 % 4 = 1 by decide, Nat.one_pow]
      have p25 : 25 ^ d x % 4 = 1 := by
        rw [Nat.pow_mod, show 25 % 4 = 1 by decide, Nat.one_pow]
      have r9 : (α * 9 ^ b x) % 4 = α % 4 := by
        rw [Nat.mul_mod, p9, Nat.mul_one, Nat.mod_mod]
      have r25 : (β * 25 ^ d x) % 4 = β % 4 := by
        rw [Nat.mul_mod, p25, Nat.mul_one, Nat.mod_mod]
      have := eqn x
      omega
    have hp : P (F x) := by
      dsimp only [F]
      rw [← Nat.sub_sub]
      exact ((facts (start x.1) (d x)).2 x.2.2.2).2 (Nat.le_of_lt fits)
    exact ⟨pos, mod4, translated_column (ugood x.2.2.1) x.2.1.val α (b x)
      (by have := (bd x).1; omega) (Nat.le_of_lt fits), hp, b x, d x, (bd x).1, (bd x).2, dd x, eqn x⟩

/-- A single separation modulus works for up to three column blocks per row block. -/
theorem enough_width {t : Nat} (ht : 1 ≤ t) : 27 * t ≤ 3 ^ (2 * t + 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hz : t = 0
    · subst t; decide
    · have prev := ih (by omega)
      rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 2 by omega, Nat.pow_add]
      change 27 * (t + 1) ≤ 3 ^ (2 * t + 1) * 9
      omega

/-- Number of blocks in the second direction can be chosen up to three
times the number in the first, with a corresponding period-size condition. -/
theorem repeated {n M t L R : Nat} {P : Nat → Prop}
    (ht : 1 ≤ t) (hl : L ≤ 3) (cover : 25 ^ (9 * L) ≤ 9 ^ (M + 1))
    (hc : n % 4 ≠ 0) (size : 8 * 9 ^ ((M + 1) * t) < n)
    (supply : ∀ α β : Nat, (α = 1 ∨ α = 4) → (β = 1 ∨ β = 4) → RowSupply M R n α β P) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ Family n M t (L * t) R (4 ^ a) (4 ^ c) P := by
  have height : 25 ^ (9 * (L * t)) ≤ 9 ^ ((M + 1) * t) := by
    rw [← Nat.mul_assoc, Nat.pow_mul, Nat.pow_mul 9]
    exact Nat.pow_le_pow_left cover t
  have width : 9 * (L * t) ≤ 3 ^ (2 * t + 1) := by
    have := Nat.mul_le_mul_right t hl
    exact Nat.le_trans (by omega : 9 * (L * t) ≤ 27 * t) (enough_width ht)
  have build {α β : Nat}
      (shape : (α = 4 ∧ β = 4) ∨ (α = 4 ∧ β = 1) ∨ (α = 1 ∧ β = 1))
      (h : (1 + α + β) % 4 = n % 4) : Family n M t (L * t) R α β P :=
    rectangle ht shape h size height (by omega : 2 * t + 1 + 1 ≤ 2 * (t + 1)) width
      (supply α β (by rcases shape with h | h | h <;> omega)
        (by rcases shape with h | h | h <;> omega))
  have cases4 : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases cases4 with h | h | h
  · exact ⟨1, 1, by decide, by decide, build (α := 4) (β := 4)
      (Or.inl ⟨rfl, rfl⟩) (by omega)⟩
  · exact ⟨1, 0, by decide, by decide, build (α := 4) (β := 1)
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by omega)⟩
  · exact ⟨0, 0, by decide, by decide, build (α := 1) (β := 1)
      (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by omega)⟩

/-- At least 2 R t² distinct positive residuals, or 9 R t² if n % 3 ≠ 1. -/
theorem square {n M t R : Nat} {P : Nat → Prop}
    (ht : 1 ≤ t) (hm : 13 ≤ M) (hc : n % 4 ≠ 0)
    (size : 8 * 9 ^ ((M + 1) * t) < n)
    (supply : ∀ α β : Nat, (α = 1 ∨ α = 4) → (β = 1 ∨ β = 4) → RowSupply M R n α β P) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ Family n M t t R (4 ^ a) (4 ^ c) P := by
  have h : 25 ^ (9 * 1) ≤ 9 ^ (M + 1) :=
    Nat.le_trans (by decide : 25 ^ 9 ≤ 9 ^ 14)
      (Nat.pow_le_pow_right (by decide) (by omega))
  simpa only [Nat.one_mul] using repeated ht (by decide : 1 ≤ 3) h hc size supply

/-- For M ≥ 39 the same endpoint accommodates three times as many
columns: at least 6 R t² or 27 R t² distinct positive residuals. -/
theorem triple {n M t R : Nat} {P : Nat → Prop}
    (ht : 1 ≤ t) (hm : 39 ≤ M) (hc : n % 4 ≠ 0)
    (size : 8 * 9 ^ ((M + 1) * t) < n)
    (supply : ∀ α β : Nat, (α = 1 ∨ α = 4) → (β = 1 ∨ β = 4) → RowSupply M R n α β P) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ Family n M t (3 * t) R (4 ^ a) (4 ^ c) P :=
  repeated ht (by decide : 3 ≤ 3)
    (Nat.le_trans (by decide : 25 ^ 27 ≤ 9 ^ 40)
      (Nat.pow_le_pow_right (by decide) (by omega))) hc size supply

end SunRepeatedPeriodsA62e
