import FormalConjectures.Other.Rule30

/-! Recovering the next input from a white boundary at odd distance in
moving-left coordinates. The right side of the initial strip is finite. -/

namespace W51.WestClockPivots

abbrev Rows := ℕ → ℕ → Bool

def Follows (x : Rows) : Prop :=
  ∀ t j, x (t+1) (j+2) = xor (x t j) (x t (j+1) || x t (j+2))

def singleton (anchor : ℤ) (N : ℕ) : Rows :=
  fun t j => Rule30.state (N+t) (anchor - (t : ℤ) + (j : ℤ))

theorem singleton_follows (anchor : ℤ) (N : ℕ) : Follows (singleton anchor N) := by
  intro t j
  let p : ℤ := anchor - ((t+1 : ℕ) : ℤ) + ((j+2 : ℕ) : ℤ)
  change xor (Rule30.state (N+t) (p-1))
      (Rule30.state (N+t) p || Rule30.state (N+t) (p+1)) =
    xor (Rule30.state (N+t) (anchor - (t : ℤ) + (j : ℤ)))
      (Rule30.state (N+t) (anchor - (t : ℤ) + ((j+1 : ℕ) : ℤ)) ||
       Rule30.state (N+t) (anchor - (t : ℤ) + ((j+2 : ℕ) : ℤ)))
  apply congrArg₂ (fun a b : Bool => xor a b)
  · apply congrArg (Rule30.state (N+t))
    dsimp [p]
    omega
  · apply congrArg₂ (fun a b : Bool => a || b)
    · apply congrArg (Rule30.state (N+t))
      dsimp [p]
      omega
    · apply congrArg (Rule30.state (N+t))
      dsimp [p]
      omega

private def Front (x y : Rows) (t n hi : ℕ) : Prop :=
  x t n ≠ y t n ∧ ∀ j, n < j → j ≤ hi → x t j = y t j

private theorem xor_ne {a b : Bool} (c : Bool) (h : a ≠ b) :
    xor a c ≠ xor b c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem front_succ {x y : Rows} (hx : Follows x) (hy : Follows y)
    {t n hi : ℕ} (h : Front x y t n hi) (hle : n+2 ≤ hi) :
    Front x y (t+1) (n+2) hi := by
  obtain ⟨hne, eq⟩ := h
  constructor
  · rw [hx t n, hy t n, eq (n+1) (by omega) (by omega), eq (n+2) (by omega) hle]
    exact xor_ne _ hne
  · intro j hlow hhigh
    obtain ⟨a, rfl⟩ : ∃ a, j = a+2 := ⟨j-2, by omega⟩
    rw [hx, hy, eq a (by omega) (by omega), eq (a+1) (by omega) (by omega),
      eq (a+2) (by omega) hhigh]

private theorem front_iter {x y : Rows} (hx : Follows x) (hy : Follows y)
    {t n hi : ℕ} (h : Front x y t n hi) (k : ℕ) (hle : n+2*k ≤ hi) :
    Front x y (t+k) (n+2*k) hi := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have step := front_succ hx hy (ih (by omega)) (by omega)
    convert step using 1 <;> omega

/-- If two moving-left strips agree initially through odd site 2m+1,
then agreement at that boundary m+1 ticks later forces their next bit
at site one to match. No condition on later inputs or on distant sites enters. -/
theorem odd_boundary_recovers_input {x y : Rows} (hx : Follows x) (hy : Follows y)
    (t m : ℕ) (hrow : ∀ j, j ≤ 2*m+1 → x t j = y t j)
    (hwall : x (t+1+m) (2*m+1) = y (t+1+m) (2*m+1)) :
    x (t+1) 1 = y (t+1) 1 := by
  by_contra ne
  have h : Front x y (t+1) 1 (2*m+1) := by
    refine ⟨ne, ?_⟩
    intro j hj hle
    obtain ⟨a, rfl⟩ : ∃ a, j = a+2 := ⟨j-2, by omega⟩
    rw [hx, hy, hrow a (by omega), hrow (a+1) (by omega), hrow (a+2) hle]
  have fin := (front_iter hx hy h m (by omega)).1
  exact fin (by simpa only [Nat.add_comm 1 (2*m)] using hwall)

/-- A time-pair test on the physical singleton orbit with independently
chosen anchors and starting ages. -/
theorem singleton_odd_pivot (a b : ℤ) (N M m : ℕ)
    (same : ∀ j, j ≤ 2*m+1 → singleton a N 0 j = singleton b M 0 j)
    (boundary : singleton a N (1+m) (2*m+1) = singleton b M (1+m) (2*m+1)) :
    singleton a N 1 1 = singleton b M 1 1 :=
  odd_boundary_recovers_input (singleton_follows a N) (singleton_follows b M)
    0 m same boundary

/-- Parity of white cells on the ray just beyond the propagating discrepancy. -/
def whiteParity (x : Rows) (t : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => xor (whiteParity x t k) (!(x (t+k) (2*k+2)))

private theorem changed_or {a b : Bool} (u v c : Bool) (h : a ≠ b) :
    xor (xor u (a || c)) (xor v (b || c)) = xor (xor u v) (!c) := by
  cases a <;> cases b <;> cases u <;> cases v <;> cases c <;> simp_all

/-- One site inside the fastest discrepancy, the difference at an even boundary
is exactly the parity of white cells on the adjacent ray. The left boundary
starts equal and the initial disagreement is at site one. -/
theorem even_boundary_parity {x y : Rows} (hx : Follows x) (hy : Follows y)
    (t m : ℕ) (zero : x t 0 = y t 0) (one : x t 1 ≠ y t 1)
    (same : ∀ j, 1 < j → j ≤ 2*m → x t j = y t j) :
    xor (x (t+m) (2*m)) (y (t+m) (2*m)) = whiteParity x t m := by
  have initial : Front x y t 1 (2*m) := ⟨one, same⟩
  have all : ∀ k, 2*k ≤ 2*m →
      xor (x (t+k) (2*k)) (y (t+k) (2*k)) = whiteParity x t k := by
    intro k
    induction k with
    | zero =>
      intro _
      change xor (x t 0) (y t 0) = false
      rw [zero]
      cases y t 0 <;> rfl
    | succ k ih =>
      intro limit
      have edge := front_iter hx hy initial k (by omega)
      have ne : x (t+k) (2*k+1) ≠ y (t+k) (2*k+1) := by
        simpa only [Nat.add_comm 1 (2*k)] using edge.1
      have eq : x (t+k) (2*k+2) = y (t+k) (2*k+2) :=
        edge.2 _ (by omega) (by omega)
      rw [show t+(k+1)=(t+k)+1 by omega, show 2*(k+1)=2*k+2 by omega,
        hx (t+k) (2*k), hy (t+k) (2*k), ← eq, changed_or _ _ _ ne, ih (by omega)]
  exact all m (Nat.le_refl _)

private def interior8 (u j : ℕ) : Bool :=
  if 1 ≤ j ∧ j < 8 then u.testBit (j-1) else false

/-- An allowed move of a width-eight strip bounded by white cells at 0 and 8.
The next bit at site one is the exterior input. -/
def CompatibleEight (u v : ℕ) : Prop :=
  ∀ j : Fin 7, interior8 v (j.val+2) =
    xor (interior8 u j.val) (interior8 u (j.val+1) || interior8 u (j.val+2))

instance (u v : ℕ) : Decidable (CompatibleEight u v) := by
  unfold CompatibleEight
  infer_instance

/-- These two cycles start with the same word and choose opposite site-one
bits at the next tick. The white boundary is preserved around both cycles. -/
theorem width_eight_fork :
    CompatibleEight 7 18 ∧ CompatibleEight 18 126 ∧ CompatibleEight 126 7 ∧
    CompatibleEight 7 19 ∧ CompatibleEight 19 123 ∧ CompatibleEight 123 18 ∧
    Nat.testBit 18 0 ≠ Nat.testBit 19 0 := by
  decide

end W51.WestClockPivots
