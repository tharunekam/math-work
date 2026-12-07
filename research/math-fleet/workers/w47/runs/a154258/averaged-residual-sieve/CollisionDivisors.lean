module

prelude
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Pow
public import Init.Data.Fin.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.List.Impl
public import Init.Data.List.Pairwise
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Data.List.Perm
public import Init.Omega
import Init.RCases

@[expose] public section

set_option autoImplicit false

namespace A154258.CollisionDivisors

/-- Ordered pairs of nonnegative roots whose signed difference of squares is `E`. -/
def SquarePairs (E : Int) :=
  {p : Int × Int // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ^ 2 - p.1 ^ 2 = E}

/-- A positive natural divisor of the absolute value of a signed difference. -/
def Divisors (E : Int) := {d : Nat // 0 < d ∧ d ∣ E.natAbs}

private theorem sq (x : Int) : x ^ 2 = x * x := by
  rw [Int.pow_succ, Int.pow_one]

theorem difference_of_squares (a b : Int) :
    b ^ 2 - a ^ 2 = (b + a) * (b - a) := by
  simp only [sq, Int.add_mul, Int.mul_sub]
  have cross := Int.mul_comm a b
  omega

theorem positive_sum {a b E : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : b ^ 2 - a ^ 2 = E) (hne : E ≠ 0) : 0 < b + a := by
  rcases Classical.em (0 < b + a) with hsum | hsum
  · exact hsum
  · have az : a = 0 := by omega
    have bz : b = 0 := by omega
    rw [az, bz, Int.sub_self] at h
    exact False.elim (hne h.symm)

theorem sum_divides {a b E : Int} (h : b ^ 2 - a ^ 2 = E) :
    (b + a).natAbs ∣ E.natAbs :=
  Int.natAbs_dvd_natAbs.mpr ⟨b - a, h.symm.trans (difference_of_squares a b)⟩

/-- The sum of the roots is a positive divisor for either sign of `E`. -/
def divisorParameter {E : Int} (hne : E ≠ 0) (p : SquarePairs E) : Divisors E :=
  ⟨(p.val.2 + p.val.1).natAbs,
    Int.natAbs_pos.mpr (Int.ne_of_gt (positive_sum p.property.1 p.property.2.1 p.property.2.2 hne)),
    sum_divides p.property.2.2⟩

/-- A fixed divisor determines the ordered pair. Its complementary signed factor
is the difference of the roots. This is an injection into the positive divisors
of `|E|`, with no extra factor from the sign of `E`. -/
theorem divisorParameter_injective {E : Int} (hne : E ≠ 0) (p q : SquarePairs E)
    (h : divisorParameter hne p = divisorParameter hne q) : p = q := by
  rcases p with ⟨⟨a, b⟩, ha, hb, hp⟩
  rcases q with ⟨⟨c, d⟩, hc, hd, hq⟩
  have e : (b + a).natAbs = (d + c).natAbs := congrArg Subtype.val h
  have sums : b + a = d + c := by
    calc
      b + a = ((b + a).natAbs : Int) := Int.eq_natAbs_of_nonneg (by omega)
      _ = ((d + c).natAbs : Int) := congrArg Int.ofNat e
      _ = d + c := Int.natAbs_of_nonneg (by omega)
  have products : (b + a) * (b - a) = (b + a) * (d - c) := by
    calc
      (b + a) * (b - a) = E := (difference_of_squares a b).symm.trans hp
      _ = (d + c) * (d - c) := hq.symm.trans (difference_of_squares c d)
      _ = (b + a) * (d - c) := by rw [sums]
  have positive := positive_sum ha hb hp hne
  have diffs := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt positive) products
  have ac : a = c := by omega
  have bd : b = d := by omega
  subst c
  subst d
  rfl

/-- At zero difference the only nonnegative pairs lie on the diagonal. -/
theorem zero_difference {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : b ^ 2 - a ^ 2 = 0) : b = a := by
  rcases Classical.em (b + a = 0) with z | z
  · omega
  · have prod : (b + a) * (b - a) = (b + a) * 0 := by
      rw [← difference_of_squares, h, Int.mul_zero]
    have diff := Int.eq_of_mul_eq_mul_left z prod
    omega

theorem collision_difference {k k' v v' h h' : Int}
    (coll : k ^ 2 - v ^ 2 + h = k' ^ 2 - v' ^ 2 + h') :
    v' ^ 2 - v ^ 2 = k' ^ 2 - k ^ 2 + h' - h := by
  omega

/-- On the exceptional zero-difference branch, the gaps agree. Distinct shifts
give a nonzero difference of center squares, so the same divisor injection
applies to the two centers. -/
theorem diagonal_collision {k k' v v' h h' : Int} (hk : 0 ≤ k) (hk' : 0 ≤ k')
    (hv : 0 ≤ v) (hv' : 0 ≤ v') (distinct : h ≠ h')
    (coll : k ^ 2 - v ^ 2 + h = k' ^ 2 - v' ^ 2 + h')
    (diag : k' ^ 2 - k ^ 2 + h' - h = 0) :
    v' = v ∧ h - h' ≠ 0 ∧ 0 < k' + k ∧
      (k' + k).natAbs ∣ (h - h').natAbs := by
  have centers : k' ^ 2 - k ^ 2 = h - h' := by omega
  have nonzero : h - h' ≠ 0 := by omega
  exact ⟨zero_difference hv hv' ((collision_difference coll).trans diag),
    nonzero, positive_sum hk hk' centers nonzero, sum_divides centers⟩

/-- Enumerate the positive divisors of the absolute value; when `E ≠ 0`
the length is the usual divisor count. -/
def positiveDivisors (E : Int) : List Nat :=
  (List.range (E.natAbs + 1)).filter fun d => decide (0 < d ∧ d ∣ E.natAbs)

private theorem mem_positiveDivisors {E : Int} (hne : E ≠ 0) (d : Divisors E) :
    d.val ∈ positiveDivisors E := by
  have small := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) d.property.2
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true d.property⟩

private theorem count_keys {α β : Type} (key : α → β)
    (inj : ∀ p q, key p = key q → p = q)
    (xs : List α) (distinct : xs.Nodup) (keys : List β) (covers : ∀ p, key p ∈ keys) :
    xs.length ≤ keys.length := by
  have uniq : (xs.map key).Nodup :=
    List.Pairwise.map key (fun p q ne eq => ne (inj p q eq)) distinct
  have sub : xs.map key ⊆ keys := by
    intro y hy
    obtain ⟨x, _, eq⟩ := List.mem_map.mp hy
    exact eq ▸ covers x
  simpa only [List.length_map] using uniq.length_le_of_subset sub

/-- Every finite list of distinct nonnegative ordered pairs giving a fixed
nonzero difference of squares has length at most the divisor count of `|E|`. -/
theorem nonzero_collision_count {E : Int} (hne : E ≠ 0)
    (pairs : List (SquarePairs E)) (distinct : pairs.Nodup) :
    pairs.length ≤ (positiveDivisors E).length :=
  count_keys (fun p => (divisorParameter hne p).val)
    (fun p q eq => divisorParameter_injective hne p q (Subtype.ext eq))
    pairs distinct (positiveDivisors E) (fun p => mem_positiveDivisors hne (divisorParameter hne p))

private def divisorGapGrid (ds : List Nat) (B : Nat) : List (Nat × Nat) :=
  ds.flatMap fun d => (List.range (B + 1)).map fun g => (d, g)

private theorem grid_size (ds : List Nat) (B : Nat) :
    (divisorGapGrid ds B).length = ds.length * (B + 1) := by
  induction ds with
  | nil => exact (Nat.zero_mul (B + 1)).symm
  | cons d ds ih =>
    change (((List.range (B + 1)).map fun g => (d, g)) ++ divisorGapGrid ds B).length =
      (ds.length + 1) * (B + 1)
    rw [List.length_append, List.length_map, List.length_range, ih, Nat.succ_mul, Nat.add_comm]

/-- With two distinct shifts fixed, the diagonal case has a nonzero center
difference `E = h - h'` and a common gap in `0,…,B`. Its count is at most
`(B + 1) τ(|E|)`, with ordered centers and with the zero gap included. -/
theorem diagonal_collision_count {E : Int} (hne : E ≠ 0) (B : Nat)
    (pairs : List (SquarePairs E × Fin (B + 1))) (distinct : pairs.Nodup) :
    pairs.length ≤ (positiveDivisors E).length * (B + 1) := by
  let key (p : SquarePairs E × Fin (B + 1)) := ((divisorParameter hne p.1).val, p.2.val)
  have inj (p q : SquarePairs E × Fin (B + 1)) (eq : key p = key q) : p = q := by
    have first := divisorParameter_injective hne p.1 q.1 (Subtype.ext (congrArg Prod.fst eq))
    have second : p.2 = q.2 := Fin.ext (congrArg Prod.snd eq)
    exact Prod.ext first second
  have covers (p : SquarePairs E × Fin (B + 1)) : key p ∈ divisorGapGrid (positiveDivisors E) B :=
    List.mem_flatMap.mpr ⟨_, mem_positiveDivisors hne (divisorParameter hne p.1),
      List.mem_map.mpr ⟨p.2.val, List.mem_range.mpr p.2.isLt, rfl⟩⟩
  have bound := count_keys key inj pairs distinct _ covers
  rw [grid_size] at bound
  exact bound

#print axioms nonzero_collision_count
#print axioms diagonal_collision_count
#print axioms divisorParameter_injective
#print axioms zero_difference
#print axioms diagonal_collision

end A154258.CollisionDivisors
