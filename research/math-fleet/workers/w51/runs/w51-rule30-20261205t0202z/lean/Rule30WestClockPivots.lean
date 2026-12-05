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
      rfl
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

theorem even_coordinates_recover {x y : Rows} (hx : Follows x) (hy : Follows y)
    (t m : ℕ) (evens : ∀ h, h ≤ m → x t (2*h) = y t (2*h))
    (wall : ∀ h, h ≤ m → x (t+h) (2*m+1) = y (t+h) (2*m+1)) :
    ∀ j, j ≤ 2*m+1 → x t j = y t j := by
  classical
  intro j hj
  by_contra ne
  let bad := (Finset.range (2*m+1+1)).filter (fun n => x t n ≠ y t n)
  have jbad : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ne⟩
  let nonempty : bad.Nonempty := ⟨j, jbad⟩
  let n := bad.max' nonempty
  have nbad : n ∈ bad := Finset.max'_mem bad _
  obtain ⟨nr, neq⟩ := Finset.mem_filter.mp nbad
  have nle := Finset.mem_range.mp nr
  have front : Front x y t n (2*m+1) := by
    refine ⟨neq, ?_⟩
    intro a hgt hle
    by_contra hdiff
    have habad : a ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdiff⟩
    have hn : a ≤ n := Finset.le_max' bad a habad
    omega
  have odd : n%2 = 1 := by
    by_contra even
    have he := evens (n/2) (by omega)
    rw [show 2*(n/2)=n by omega] at he
    exact neq he
  let k := (2*m+1-n)/2
  have nd : n+2*k = 2*m+1 := by dsimp [k]; omega
  have hit := (front_iter hx hy front k (Nat.le_of_eq nd)).1
  rw [nd] at hit
  exact hit (wall k (by dsimp [k]; omega))

private theorem trace_of_evens {x y : Rows} (hx : Follows x) (hy : Follows y)
    (m : ℕ) (left : ∀ t, x t 0 = y t 0)
    (right : ∀ t, x t (2*m+1) = y t (2*m+1))
    (evens : ∀ q : Fin m, x 0 (2*(q.val+1)) = y 0 (2*(q.val+1))) :
    (fun t => x t 1) = (fun t => y t 1) := by
  have all : ∀ t j, j ≤ 2*m+1 → x t j = y t j := by
    intro t
    induction t with
    | zero =>
      apply even_coordinates_recover hx hy 0 m
      · intro h hle
        cases h with
        | zero => exact left 0
        | succ q => exact evens ⟨q, by omega⟩
      · intro h _
        simpa using right h
    | succ t ih =>
      intro j hle
      cases j with
      | zero => exact left _
      | succ j =>
        cases j with
        | zero => exact odd_boundary_recovers_input hx hy t m ih (right _)
        | succ j =>
          change x (t+1) (j+2) = y (t+1) (j+2)
          rw [hx, hy, ih j (by omega), ih (j+1) (by omega), ih (j+2) hle]
  exact funext (fun t => all t 1 (by omega))

/-- The number of distinct site-one phase traces between two white boundaries
at odd distance 2m+1 is at most 2^m. -/
theorem odd_phase_card (n m : ℕ) (z : Fin n → Rows) (law : ∀ a, Follows (z a))
    (left : ∀ a t, z a t 0 = false)
    (right : ∀ a t, z a t (2*m+1) = false)
    (distinct : Function.Injective (fun a => fun t => z a t 1)) :
    n ≤ 2^m := by
  let encode (a : Fin n) (q : Fin m) := z a 0 (2*(q.val+1))
  have inj : Function.Injective encode := by
    intro a b eq
    apply distinct
    apply trace_of_evens (law a) (law b) m
    · intro t
      exact (left a t).trans (left b t).symm
    · intro t
      exact (right a t).trans (right b t).symm
    · exact fun q => congrFun eq q
  have count := Fintype.card_le_of_injective encode inj
  simpa using count

end W51.WestClockPivots
