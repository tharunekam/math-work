import UnarySupplierPath

/-! A supplier path is followed from child to parent. A step records the
positive binary width and the product of the side children. Encoding the
latter as `sideExcess + 1` includes the unary case without an extra hypothesis. -/
namespace BranchPathGain

structure Step where
  jump : Nat
  sideExcess : Nat

def multiplier (s : Step) : Nat := 2 ^ (s.jump + 1)

def next (s : Step) (v : Nat) : Nat :=
  multiplier s * (s.sideExcess + 1) * v - 1

def endpoint (v : Nat) : List Step → Nat
  | [] => v
  | s :: ss => endpoint (next s v) ss

/-- Endpoint of the same binary jumps with every side product set to one. -/
def unaryEndpoint (v : Nat) : List Step → Nat
  | [] => v
  | s :: ss => unaryEndpoint (multiplier s * v - 1) ss

/-- Product of the binary multipliers in a suffix of the path. -/
def scale : List Step → Nat
  | [] => 1
  | s :: ss => multiplier s * scale ss

theorem scale_eq_pow_width (ss : List Step) :
    scale ss = 2 ^ UnarySupplierPath.width (ss.map Step.jump) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [scale, List.map_cons, UnarySupplierPath.width, multiplier, ih, Nat.pow_add]

theorem unaryEndpoint_eq_advance (ss : List Step) (v : Nat) :
    unaryEndpoint v ss = UnarySupplierPath.advance v (ss.map Step.jump) := by
  induction ss generalizing v with
  | nil => rfl
  | cons s ss ih => exact ih _

/-- Each side factor is charged at the actual child value, before moving to its parent. -/
def gain (v : Nat) : List Step → Nat
  | [] => 0
  | s :: ss => scale ss * (multiplier s * s.sideExcess * v) + gain (next s v) ss

theorem two_le_multiplier (s : Step) : 2 ≤ multiplier s := by
  exact Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left 1 s.jump)

private theorem unary_pos {v : Nat} (hv : 0 < v) (s : Step) :
    0 < multiplier s * v - 1 := by
  have h := Nat.mul_le_mul_left (multiplier s) hv
  simp only [Nat.mul_one] at h
  have := two_le_multiplier s
  omega

private theorem restored (s : Step) {v : Nat} (hv : 0 < v) :
    next s v + 1 = multiplier s * s.sideExcess * v + multiplier s * v := by
  have h := unary_pos hv s
  unfold next
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
  omega

private theorem next_pos (s : Step) {v : Nat} (hv : 0 < v) : 0 < next s v := by
  have := restored s hv
  have := unary_pos hv s
  omega

private theorem unary_shift (ss : List Step) {v : Nat} (hv : 0 < v) (d : Nat) :
    unaryEndpoint (v + d) ss = unaryEndpoint v ss + scale ss * d := by
  induction ss generalizing v d with
  | nil => simp [unaryEndpoint, scale]
  | cons s ss ih =>
    have h := unary_pos hv s
    have split : multiplier s * (v + d) - 1 = (multiplier s * v - 1) + multiplier s * d := by
      rw [Nat.mul_add]
      omega
    simp only [unaryEndpoint, split, scale]
    rw [ih h]
    ac_rfl

/-- Exact accumulated difference between a branching path and its unary counterpart. -/
theorem endpoint_eq_unary_add_gain (ss : List Step) {v : Nat} (hv : 0 < v) :
    endpoint v ss = unaryEndpoint v ss + gain v ss := by
  induction ss generalizing v with
  | nil => simp [endpoint, unaryEndpoint, gain]
  | cons s ss ih =>
    have hr := restored s hv
    have hu := unary_pos hv s
    have split : next s v = (multiplier s * v - 1) + multiplier s * s.sideExcess * v := by omega
    simp only [endpoint, unaryEndpoint, gain]
    rw [ih (next_pos s hv)]
    rw [show unaryEndpoint (next s v) ss =
      unaryEndpoint (multiplier s * v - 1) ss + scale ss * (multiplier s * s.sideExcess * v) by
        rw [split, unary_shift ss hu]]
    omega

private theorem gain_suffix (pre post : List Step) (v : Nat) :
    gain (endpoint v pre) post ≤ gain v (pre ++ post) := by
  induction pre generalizing v with
  | nil => simp [endpoint]
  | cons s pre ih =>
    simp only [List.cons_append, endpoint, gain]
    exact Nat.le_trans (ih (next s v)) (Nat.le_add_left _ _)

/-- A single side product at least `e + 1` already forces this endpoint
increase, even in the presence of other branching vertices on either side. -/
theorem marked_side_bound (pre post : List Step) (s : Step) {v e : Nat}
    (hv : 0 < v) (he : e ≤ s.sideExcess) :
    unaryEndpoint v (pre ++ s :: post) +
      scale post * (multiplier s * e * endpoint v pre) ≤ endpoint v (pre ++ s :: post) := by
  rw [endpoint_eq_unary_add_gain (pre ++ s :: post) hv]
  apply Nat.add_le_add_left
  have bound := gain_suffix pre (s :: post) v
  have single := Nat.mul_le_mul_left (scale post)
    (Nat.mul_le_mul_right (endpoint v pre) (Nat.mul_le_mul_left (multiplier s) he))
  exact Nat.le_trans single (Nat.le_trans (Nat.le_add_right _ _) bound)

private theorem cutoff_factor_ge_two (s : Step) :
    2 ≤ multiplier s * (s.sideExcess + 1) := by
  have hpow := two_le_multiplier s
  have hside := Nat.mul_le_mul_left (multiplier s)
    (show 1 ≤ s.sideExcess + 1 by omega)
  rw [Nat.mul_one] at hside
  omega

private theorem cutoff_scaled_lower (s : Step) (v : Nat) :
    multiplier s * (s.sideExcess + 1) * (v - 1) ≤ next s v - 1 := by
  cases v with
  | zero => simp
  | succ v =>
    let c := multiplier s * (s.sideExcess + 1)
    have h : 2 ≤ c := cutoff_factor_ge_two s
    change c * (v.succ - 1) ≤ c * v.succ - 1 - 1
    rw [Nat.succ_sub_one, Nat.mul_succ c v]
    omega

/-- Each later edge at least doubles the current value minus one, including
edges that have further side children. -/
theorem suffix_doubling_lower (ss : List Step) (v : Nat) :
    2 ^ ss.length * (v - 1) ≤ endpoint v ss - 1 := by
  induction ss generalizing v with
  | nil => simp [endpoint]
  | cons s tail ih =>
    have htwo := Nat.mul_le_mul_right (v - 1) (cutoff_factor_ge_two s)
    have hstep := Nat.le_trans htwo (cutoff_scaled_lower s v)
    calc
      2 ^ (s :: tail).length * (v - 1)
          = 2 ^ tail.length * (2 * (v - 1)) := by
              rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 2 ^ tail.length * (next s v - 1) := Nat.mul_le_mul_left _ hstep
      _ ≤ endpoint v (s :: tail) - 1 := ih (next s v)

/-- A rank-k input with deficit below its scale lies strictly above the
scaled lower boundary, before any parent edges. -/
private theorem cutoff_rank_lower {X v u k : Nat} (hX : 0 < X)
    (hrep : v + u = 2 ^ k * X) (hu : u < 2 ^ k) :
    2 ^ k * (X - 1) ≤ v - 1 := by
  have hX' : X = (X - 1) + 1 := by omega
  conv at hrep => rhs; rw [hX', Nat.mul_add, Nat.mul_one]
  omega

/-- Once the first multiplier times the initial rank scale reaches the cutoff,
the endpoint stays beyond it, gaining at least one binary rank per later edge. -/
theorem endpoint_horizon_cutoff (s : Step) (ss : List Step) {X v u k H : Nat}
    (hX : 0 < X) (hrep : v + u = 2 ^ k * X) (hu : u < 2 ^ k)
    (hcut : 2 ^ (H + 1) ≤ multiplier s * (s.sideExcess + 1) * 2 ^ k) :
    2 ^ (H + 1 + ss.length) * (X - 1) ≤ endpoint v (s :: ss) - 1 := by
  let c := multiplier s * (s.sideExcess + 1)
  have hbranch : 2 ^ (H + 1) * (X - 1) ≤ next s v - 1 := by
    calc
      _ ≤ (c * 2 ^ k) * (X - 1) := Nat.mul_le_mul_right _ hcut
      _ = c * (2 ^ k * (X - 1)) := Nat.mul_assoc _ _ _
      _ ≤ c * (v - 1) := Nat.mul_le_mul_left _ (cutoff_rank_lower hX hrep hu)
      _ ≤ next s v - 1 := cutoff_scaled_lower s v
  calc
    _ = 2 ^ ss.length * (2 ^ (H + 1) * (X - 1)) := by
          rw [Nat.pow_add, Nat.mul_comm (2 ^ (H + 1)) (2 ^ ss.length), Nat.mul_assoc]
    _ ≤ 2 ^ ss.length * (next s v - 1) := Nat.mul_le_mul_left _ hbranch
    _ ≤ _ := suffix_doubling_lower ss (next s v)

end BranchPathGain
