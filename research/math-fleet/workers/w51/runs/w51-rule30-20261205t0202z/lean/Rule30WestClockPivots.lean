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

end W51.WestClockPivots
