module

prelude
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Int.Pow
public import Init.Data.Fin.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.List.Impl
public import Init.Data.List.Pairwise
public import Init.Data.List.Range
public import Init.Data.List.MinMax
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
    (xs : List α) (distinct : xs.Nodup) (keys : List β) (covers : ∀ p ∈ xs, key p ∈ keys) :
    xs.length ≤ keys.length := by
  have uniq : (xs.map key).Nodup :=
    List.Pairwise.map key (fun p q ne eq => ne (inj p q eq)) distinct
  have sub : xs.map key ⊆ keys := by
    intro y hy
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp hy
    exact eq ▸ covers x hx
  simpa only [List.length_map] using uniq.length_le_of_subset sub

/-- Every finite list of distinct nonnegative ordered pairs giving a fixed
nonzero difference of squares has length at most the divisor count of `|E|`. -/
theorem nonzero_collision_count {E : Int} (hne : E ≠ 0)
    (pairs : List (SquarePairs E)) (distinct : pairs.Nodup) :
    pairs.length ≤ (positiveDivisors E).length :=
  count_keys (fun p => (divisorParameter hne p).val)
    (fun p q eq => divisorParameter_injective hne p q (Subtype.ext eq))
    pairs distinct (positiveDivisors E) (fun p _ => mem_positiveDivisors hne (divisorParameter hne p))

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
  have bound := count_keys key inj pairs distinct _ (fun p _ => covers p)
  rw [grid_size] at bound
  exact bound

private theorem square_bounds {v B : Int} (hv : 0 ≤ v) (hb : v ≤ B) :
    0 ≤ v ^ 2 ∧ v ^ 2 ≤ B ^ 2 := by
  rw [sq, sq]
  refine ⟨Int.mul_nonneg hv hv, ?_⟩
  calc
    v * v ≤ B * v := Int.mul_le_mul_of_nonneg_right hb hv
    _ ≤ B * B := Int.mul_le_mul_of_nonneg_left hb (by omega)

/-- For fixed first center and shifts, gaps bounded by `B` constrain the
second squared center to an interval of width `2B²`. -/
theorem collision_center_window {k k' v v' h h' B : Int}
    (hv : 0 ≤ v) (hv' : 0 ≤ v') (hb : v ≤ B) (hb' : v' ≤ B)
    (coll : k ^ 2 - v ^ 2 + h = k' ^ 2 - v' ^ 2 + h') :
    k ^ 2 + h - h' - B ^ 2 ≤ k' ^ 2 ∧ k' ^ 2 ≤ k ^ 2 + h - h' + B ^ 2 := by
  have lo := square_bounds hv hb
  have hi := square_bounds hv' hb'
  constructor <;> omega

/-- Consecutive possible squared centers above `L` are separated by at least
`2L+1`; the same lower bound multiplies the full center difference. -/
theorem center_separation {L a b : Int} (ha : L ≤ a) (hab : a < b) :
    (2 * L + 1) * (b - a) ≤ b ^ 2 - a ^ 2 := by
  rw [difference_of_squares]
  exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)

private theorem center_offset {L A W a b : Int} (hL : 0 ≤ L) (ha : L ≤ a) (hab : a ≤ b)
    (lo : A ≤ a ^ 2) (hi : b ^ 2 ≤ A + W) :
    b - a ≤ W / (2 * L + 1) := by
  apply Int.le_ediv_of_mul_le (by omega)
  rw [Int.mul_comm (b - a)]
  rcases Classical.em (a = b) with eq | ne
  · subst b
    rw [Int.sub_self, Int.mul_zero]
    omega
  · have sep := center_separation ha (show a < b by omega)
    omega

/-- An arbitrary finite set of integer centers at least `L ≥ 0` whose squares
lie in a closed interval of width `W` has at most `1+⌊W/(2L+1)⌋` elements.
The closed interval convention includes both endpoints. -/
theorem center_window_count {L A W : Int} (hL : 0 ≤ L) (centers : List Int)
    (distinct : centers.Nodup)
    (window : ∀ k ∈ centers, L ≤ k ∧ A ≤ k ^ 2 ∧ k ^ 2 ≤ A + W) :
    centers.length ≤ (W / (2 * L + 1)).toNat + 1 := by
  rcases Classical.em (centers = []) with nil | nonempty
  · subst centers
    exact Nat.zero_le _
  · let a := centers.min nonempty
    have amin : a ∈ centers := List.min_mem nonempty
    have ha := window a amin
    let key (k : Int) := k - a
    let width := (W / (2 * L + 1)).toNat + 1
    have inj (p q : Int) (eq : key p = key q) : p = q := by
      change p - a = q - a at eq
      omega
    have covers (k : Int) (hk : k ∈ centers) : key k ∈ (List.range width).map Int.ofNat := by
      have ak : a ≤ k := List.min_le_of_mem hk
      have hk' := window k hk
      have top := center_offset hL ha.1 ak ha.2.1 hk'.2.2
      have inside : (k - a).toNat < width := by
        dsimp [width]
        omega
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr inside, Int.toNat_of_nonneg (by omega)⟩
    have total := count_keys key inj centers distinct _ covers
    simpa only [List.length_map, List.length_range] using total

/-- For a fixed first center and fixed ordered shifts, this is the finite
bound for the number of second centers that actually support a collision. -/
theorem fixed_center_collision_count {L k h h' B : Int} (hL : 0 ≤ L)
    (centers : List Int) (distinct : centers.Nodup)
    (occurs : ∀ k' ∈ centers, L ≤ k' ∧ ∃ v v' : Int,
      0 ≤ v ∧ 0 ≤ v' ∧ v ≤ B ∧ v' ≤ B ∧
      k ^ 2 - v ^ 2 + h = k' ^ 2 - v' ^ 2 + h') :
    centers.length ≤ (2 * B ^ 2 / (2 * L + 1)).toNat + 1 := by
  apply center_window_count (A := k ^ 2 + h - h' - B ^ 2) hL centers distinct
  intro k' mem
  obtain ⟨lower, v, v', hv, hv', hb, hb', coll⟩ := occurs k' mem
  have w := collision_center_window hv hv' hb hb' coll
  exact ⟨lower, w.1, by omega⟩

/-- The divisor count in each ordinary fiber only needs arguments of absolute
value at most `B²`. -/
theorem collision_error_bounds {k k' v v' h h' B : Int}
    (hv : 0 ≤ v) (hv' : 0 ≤ v') (hb : v ≤ B) (hb' : v' ≤ B)
    (coll : k ^ 2 - v ^ 2 + h = k' ^ 2 - v' ^ 2 + h') :
    -(B ^ 2) ≤ k' ^ 2 - k ^ 2 + h' - h ∧
      k' ^ 2 - k ^ 2 + h' - h ≤ B ^ 2 := by
  have first := square_bounds hv hb
  have second := square_bounds hv' hb'
  constructor <;> omega

/-- The three integer coordinates counted for an ordinary collision at fixed
first center and fixed shifts. Proof fields record the window and the equation. -/
structure OrdinaryTriple (L k h h' B : Int) where
  center : Int
  leftGap : Int
  rightGap : Int
  lower : L ≤ center
  leftNonneg : 0 ≤ leftGap
  rightNonneg : 0 ≤ rightGap
  leftBound : leftGap ≤ B
  rightBound : rightGap ≤ B
  collision : k ^ 2 - leftGap ^ 2 + h = center ^ 2 - rightGap ^ 2 + h'
  nonzero : center ^ 2 - k ^ 2 + h' - h ≠ 0

private def ordinaryKey {L k h h' B : Int} (p : OrdinaryTriple L k h h' B) :=
  (p.center, (p.rightGap + p.leftGap).natAbs)

private theorem ordinaryKey_injective {L k h h' B : Int} (p q : OrdinaryTriple L k h h' B)
    (eq : ordinaryKey p = ordinaryKey q) : p = q := by
  rcases p with ⟨a, b, c, _, hb, hc, _, _, first, nonzero⟩
  rcases q with ⟨x, y, z, _, hy, hz, _, _, second, _⟩
  have ax : a = x := congrArg Prod.fst eq
  subst x
  let E := a ^ 2 - k ^ 2 + h' - h
  let u : SquarePairs E := ⟨(b, c), hb, hc, collision_difference first⟩
  let v : SquarePairs E := ⟨(y, z), hy, hz, collision_difference second⟩
  have same : u = v := divisorParameter_injective nonzero u v (Subtype.ext (congrArg Prod.snd eq))
  have left : b = y := congrArg (fun t : SquarePairs E => t.val.1) same
  have right : c = z := congrArg (fun t : SquarePairs E => t.val.2) same
  subst y
  subst z
  rfl

private theorem center_support (xs : List Int) :
    ∃ ys : List Int, ys.Nodup ∧ ∀ a, a ∈ ys ↔ a ∈ xs := by
  induction xs with
  | nil => exact ⟨[], List.Pairwise.nil, fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys, distinct, mem⟩ := ih
    rcases Classical.em (x ∈ ys) with already | fresh
    · refine ⟨ys, distinct, ?_⟩
      intro a
      constructor
      · intro ha
        exact List.mem_cons_of_mem _ ((mem a).mp ha)
      · intro ha
        rcases List.mem_cons.mp ha with eq | prior
        · rw [eq]
          exact already
        · exact (mem a).mpr prior
    · refine ⟨x :: ys, List.nodup_cons.mpr ⟨fresh, distinct⟩, ?_⟩
      intro a
      simp only [List.mem_cons, mem]

private def centerDivisors (E : Int → Int) (cs : List Int) : List (Int × Nat) :=
  cs.flatMap fun c => (positiveDivisors (E c)).map fun d => (c, d)

private theorem centerDivisors_size (E : Int → Int) (cs : List Int) (T : Nat)
    (cap : ∀ c ∈ cs, (positiveDivisors (E c)).length ≤ T) :
    (centerDivisors E cs).length ≤ cs.length * T := by
  induction cs with
  | nil => exact Nat.le_of_eq (Nat.zero_mul T).symm
  | cons c cs ih =>
    have head := cap c (List.mem_cons_self ..)
    have rest := ih (fun x hx => cap x (List.mem_cons_of_mem _ hx))
    change (((positiveDivisors (E c)).map fun d => (c, d)) ++ centerDivisors E cs).length ≤
      (cs.length + 1) * T
    rw [List.length_append, List.length_map, Nat.succ_mul]
    omega

/-- At fixed first center and fixed ordered shifts, count all ordinary ordered
collision triples. The maximum divisor count is needed only on
`0 < |E| ≤ B²`. Each second center accounts for its own divisor list. -/
theorem ordinary_collision_count {L k h h' B : Int} (hL : 0 ≤ L)
    (triples : List (OrdinaryTriple L k h h' B)) (distinct : triples.Nodup) (T : Nat)
    (divisorBound : ∀ E : Int, E ≠ 0 → -(B ^ 2) ≤ E → E ≤ B ^ 2 →
      (positiveDivisors E).length ≤ T) :
    triples.length ≤ ((2 * B ^ 2 / (2 * L + 1)).toNat + 1) * T := by
  let E (c : Int) := c ^ 2 - k ^ 2 + h' - h
  obtain ⟨cs, unique, mem⟩ := center_support (triples.map fun p => p.center)
  have witness (c : Int) (hc : c ∈ cs) : ∃ p ∈ triples, p.center = c :=
    List.mem_map.mp ((mem c).mp hc)
  have count : cs.length ≤ (2 * B ^ 2 / (2 * L + 1)).toNat + 1 := by
    apply fixed_center_collision_count (k := k) (h := h) (h' := h') hL cs unique
    intro c hc
    obtain ⟨p, _, eq⟩ := witness c hc
    subst c
    exact ⟨p.lower, p.leftGap, p.rightGap, p.leftNonneg, p.rightNonneg,
      p.leftBound, p.rightBound, p.collision⟩
  have cap (c : Int) (hc : c ∈ cs) : (positiveDivisors (E c)).length ≤ T := by
    obtain ⟨p, _, eq⟩ := witness c hc
    subst c
    have absBound := collision_error_bounds p.leftNonneg p.rightNonneg p.leftBound p.rightBound p.collision
    exact divisorBound (E p.center) p.nonzero absBound.1 absBound.2
  have covers (p : OrdinaryTriple L k h h' B) (hp : p ∈ triples) :
      ordinaryKey p ∈ centerDivisors E cs := by
    let pair : SquarePairs (E p.center) :=
      ⟨(p.leftGap, p.rightGap), p.leftNonneg, p.rightNonneg, collision_difference p.collision⟩
    exact List.mem_flatMap.mpr ⟨p.center, (mem _).mpr (List.mem_map_of_mem hp),
      List.mem_map.mpr ⟨_, mem_positiveDivisors p.nonzero (divisorParameter p.nonzero pair), rfl⟩⟩
  exact Nat.le_trans (count_keys ordinaryKey ordinaryKey_injective triples distinct _ covers)
    (Nat.le_trans (centerDivisors_size E cs T cap) (Nat.mul_le_mul_right T count))

#print axioms ordinary_collision_count
#print axioms fixed_center_collision_count
#print axioms collision_error_bounds
#print axioms center_window_count
#print axioms collision_center_window
#print axioms nonzero_collision_count
#print axioms diagonal_collision_count
#print axioms divisorParameter_injective
#print axioms zero_difference
#print axioms diagonal_collision

end A154258.CollisionDivisors
