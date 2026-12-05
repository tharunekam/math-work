import OMAStatements.S_mo_314229
import Mathlib

/-!
The square inventories are from @yuka30240's LeftToSolve desk note #1114138.
Worker W101 reconstructed their coordinates in SevenSquares140.lean. The
coverage lemmas below are the three double-counting lemmas from W101's
packing/prefix-macro/ScanCells.lean, specialized afterward to registered Tiles.
-/

namespace W101Side140Area
open OMA.S_mo_314229
open scoped BigOperators

private theorem sum_slices (K : Finset ℕ) (S : ℕ) (lo len value : ℕ → ℕ)
    (bound : ∀ k ∈ K, lo k + len k ≤ S) :
    (∑ t ∈ Finset.range S, ∑ k ∈ K.filter (fun i => lo i ≤ t ∧ t < lo i + len i), value k)
    = ∑ k ∈ K, len k * value k := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_filter]
  have interval : (Finset.range S).filter (fun t => lo k ≤ t ∧ t < lo k + len k) =
      Finset.Ico (lo k) (lo k + len k) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨And.right, fun h => ⟨lt_of_lt_of_le h.2 (bound k hk),h⟩⟩
  simp [interval]

private theorem filled_line (J : Finset ℕ) (S : ℕ) (lo len : ℕ → ℕ)
    (bound : ∀ k ∈ J, lo k + len k ≤ S)
    (cover : ∀ t < S, ∃! k, k ∈ J ∧ lo k ≤ t ∧ t < lo k + len k) :
    (∑ k ∈ J, len k) = S := by
  have one (t : ℕ) (ht : t < S) :
      (J.filter (fun k => lo k ≤ t ∧ t < lo k + len k)).card = 1 := by
    obtain ⟨i,hi,unique⟩ := cover t ht
    apply Finset.card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun hj => unique j hj, fun e => e ▸ hi⟩
  have h := sum_slices J S lo len (fun _ => 1) bound
  calc
    _ = ∑ t ∈ Finset.range S, (J.filter (fun k => lo k ≤ t ∧ t < lo k + len k)).card := by
      simpa using h.symm
    _ = ∑ _t ∈ Finset.range S, (1 : ℕ) :=
      Finset.sum_congr rfl (fun t ht => one t (Finset.mem_range.mp ht))
    _ = _ := by simp

private theorem filled_slices (K : Finset ℕ) (S : ℕ) (lo aux width height : ℕ → ℕ)
    (bound : ∀ k ∈ K, lo k + width k ≤ S)
    (cover : ∀ x < S, ∀ y < S, ∃! k, k ∈ K ∧ lo k ≤ x ∧ x < lo k + width k ∧
      aux k ≤ y ∧ y < aux k + height k) (t : ℕ) (ht : t < S) :
    (∑ k ∈ K.filter (fun i => aux i ≤ t ∧ t < aux i + height i), width k) = S := by
  apply filled_line _ S lo width (fun k hk => bound k (Finset.mem_filter.mp hk).1)
  intro x hx
  obtain ⟨k,⟨hk,hx₀,hx₁,hy₀,hy₁⟩,unique⟩ := cover x hx t ht
  refine ⟨k,⟨Finset.mem_filter.mpr ⟨hk,hy₀,hy₁⟩,hx₀,hx₁⟩,?_⟩
  rintro j ⟨hj,h₀,h₁⟩
  obtain ⟨hj,a,b⟩ := Finset.mem_filter.mp hj
  exact unique j ⟨hj,h₀,h₁,a,b⟩


/-- The side occurring in any exact registered placement determines its area. -/
theorem area_of_cover (K : Finset ℕ) (s : ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool)
    (fit : ∀ k ∈ K, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s)
    (cover : ∀ u < s, ∀ v < s, ∃! k, k ∈ K ∧ x k ≤ u ∧ u < x k + wd k (r k) ∧
      y k ≤ v ∧ v < y k + ht k (r k)) :
    (∑ k ∈ K, k * (k+1)) = s^2 := by
  let w := fun k => wd k (r k)
  let h := fun k => ht k (r k)
  have row := filled_slices K s x y w h (fun k hk => (fit k hk).1) cover
  calc
    _ = ∑ k ∈ K, h k * w k := by
      apply Finset.sum_congr rfl
      intro k _
      cases hr : r k <;> simp [w, h, wd, ht, hr, Nat.mul_comm]
    _ = _ := (sum_slices K s y h w (fun k hk => (fit k hk).2)).symm
    _ = ∑ _t ∈ Finset.range s, s :=
      Finset.sum_congr rfl (fun t ht => row t (Finset.mem_range.mp ht))
    _ = s^2 := by simp [pow_two]

theorem registered_tiles_area {K : Finset ℕ} (tiled : Tiles K) :
    ∃ s : ℕ, 0 < s ∧ (∑ k ∈ K, k*(k+1)) = s^2 := by
  obtain ⟨s, hs, x, y, r, fit, cover⟩ := tiled
  exact ⟨s, hs, area_of_cover K s x y r fit cover⟩

private theorem prefix_area (n : ℕ) :
    3 * (∑ k ∈ Finset.Icc 1 n, k * (k+1)) = n*(n+1)*(n+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [show n.succ = n+1 from rfl, h, Finset.sum_insert (by simp)]
    nlinarith only [ih]

/-- The last seven one-square inventories in note #1114138. -/
def anchors : Finset (Finset ℕ) :=
  {{2, 3, 10, 16, 17, 18, 22, 24, 28, 29, 30, 31, 33, 34, 37, 39, 44, 45, 46, 48},
   {2, 6, 12, 14, 15, 21, 22, 25, 27, 28, 32, 33, 34, 35, 36, 37, 42, 44, 47, 48},
   {2, 5, 12, 14, 15, 21, 22, 25, 27, 28, 31, 33, 34, 35, 36, 38, 42, 44, 47, 48},
   {1, 2, 4, 10, 16, 17, 19, 20, 24, 27, 29, 30, 31, 33, 34, 37, 39, 44, 45, 47, 48},
   {1, 2, 3, 10, 16, 17, 19, 20, 23, 28, 29, 30, 31, 33, 34, 37, 39, 44, 45, 47, 48},
   {3, 4, 5, 6, 11, 12, 17, 22, 23, 24, 25, 26, 27, 29, 40, 42, 44, 45, 46, 47, 48},
   {3, 4, 12, 14, 15, 22, 23, 24, 25, 26, 27, 30, 40, 42, 44, 45, 46, 47, 48}}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem anchor_data : ∀ A ∈ anchors,
    A ⊆ Finset.Icc 1 48 ∧ (∑ k ∈ A, k*(k+1)) = 19600 := by decide

theorem equation_of_complement_side {N s : ℕ} (lo : 48 ≤ N) {A : Finset ℕ} (ha : A ∈ anchors)
    (area : (∑ k ∈ Finset.Icc 1 N \ A, k*(k+1)) = s^2) :
    3*(s^2+19600) = N*(N+1)*(N+2) := by
  obtain ⟨small, anchor_area⟩ := anchor_data A ha
  have sub : A ⊆ Finset.Icc 1 N := by
    intro k hk
    obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp (small hk)
    exact Finset.mem_Icc.mpr ⟨lower, upper.trans lo⟩
  have separated := Finset.sum_sdiff sub (f := fun k : ℕ => k*(k+1))
  rw [area, anchor_area] at separated
  rw [separated]
  exact prefix_area N

theorem complement_area {N : ℕ} (lo : 48 ≤ N) {A : Finset ℕ} (ha : A ∈ anchors)
    (tiled : Tiles (Finset.Icc 1 N \ A)) :
    ∃ s : ℕ, 0 < s ∧ (∑ k ∈ Finset.Icc 1 N \ A, k*(k+1)) = s^2 ∧
      3*(s^2+19600) = N*(N+1)*(N+2) := by
  obtain ⟨s, hs, area⟩ := registered_tiles_area tiled
  exact ⟨s, hs, area, equation_of_complement_side lo ha area⟩

/-- The scaled elliptic relation in integers avoids truncated subtraction. -/
theorem elliptic_iff (N s : Nat) :
    3*(s^2+19600) = N*(N+1)*(N+2) ↔
      (9 * (s : Int))^2 = (3*((N : Int)+1))^3 - 9*(3*((N : Int)+1)) - 1587600 := by
  have ce : 3*(s^2+19600) = N*(N+1)*(N+2) ↔
      (3 : Int)*((s : Int)^2+19600) = (N : Int)*(N+1)*(N+2) := by
    calc
      _ ↔ ((3*(s^2+19600) : Nat) : Int) = ((N*(N+1)*(N+2):Nat):Int) := Int.ofNat_inj.symm
      _ ↔ _ := by simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow] <;> rfl
  rw [ce]
  constructor <;> intro h <;> grind

/-- A fixed number of integer Newton steps supplies a candidate lower side.
The checker certifies the two strict square bounds for each queried prefix. -/
private def improve (area : ℕ) : ℕ → ℕ → ℕ
  | 0, guess => guess
  | k+1, guess => improve area k (min guess ((guess+area/guess)/2))

private def sideHint (n : ℕ) := improve (n*(n+1)*(n+2)/3-19600) 12 10000

private def gap (n : ℕ) : Bool :=
  if 48 ≤ n ∧ n ≠ 48 ∧ n ≠ 624 then
    decide (3*((sideHint n)^2+19600) < n*(n+1)*(n+2) ∧
      n*(n+1)*(n+2) < 3*((sideHint n+1)^2+19600))
  else true

private def allGaps : ℕ → Bool
  | 0 => true
  | n+1 => gap n && allGaps n

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem interval_gaps : allGaps 625 = true := by decide

private theorem gap_of_lt (m i : ℕ) (hm : allGaps m = true) (hi : i < m) : gap i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    have both : gap m = true ∧ allGaps m = true := by simpa [allGaps] using hm
    by_cases e : i = m
    · simpa [e] using both.1
    · exact ih both.2 (by omega)

private theorem finite_gaps (i : Fin 625) (lo : 48 ≤ i.val) (a : i.val ≠ 48) (b : i.val ≠ 624) :
    3*((sideHint i.val)^2+19600) < i.val*(i.val+1)*(i.val+2) ∧
      i.val*(i.val+1)*(i.val+2) < 3*((sideHint i.val+1)^2+19600) := by
  have h := gap_of_lt 625 i.val interval_gaps i.isLt
  simpa [gap, lo, a, b] using h

private theorem equal_sides {a b : ℕ} (he : a^2 = b^2) : a = b :=
  Nat.mul_self_inj.mp (by simpa [Nat.pow_two] using he)

/-- Exact classification of area-compatible side lengths in the closed range. -/
theorem bounded_iff (N s : ℕ) (lo : 48 ≤ N) (hi : N ≤ 624) :
    3*(s^2+19600) = N*(N+1)*(N+2) ↔
      (N=48 ∧ s=140) ∨ (N=624 ∧ s=9020) := by
  constructor
  · intro eqn
    by_cases first : N=48
    · subst N
      left
      exact ⟨rfl, equal_sides (by omega)⟩
    by_cases last : N=624
    · subst N
      right
      exact ⟨rfl, equal_sides (by omega)⟩
    obtain ⟨below,above⟩ := finite_gaps ⟨N, by omega⟩ lo first last
    change 3*(sideHint N ^ 2 + 19600) < N*(N+1)*(N+2) at below
    change N*(N+1)*(N+2) < 3*((sideHint N+1)^2+19600) at above
    by_cases h : s ≤ sideHint N
    · have sq : s^2 ≤ (sideHint N)^2 := Nat.pow_le_pow_left h 2
      omega
    · have hs : sideHint N + 1 ≤ s := by omega
      have sq : (sideHint N+1)^2 ≤ s^2 := Nat.pow_le_pow_left hs 2
      omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide

theorem bounded_complement {N : ℕ} (lo : 48 ≤ N) (hi : N ≤ 624)
    {A : Finset ℕ} (ha : A ∈ anchors) (tiled : Tiles (Finset.Icc 1 N \ A)) :
    ∃ s : ℕ, (∑ k ∈ Finset.Icc 1 N \ A, k*(k+1)) = s^2 ∧
       ((N=48 ∧ s=140) ∨ (N=624 ∧ s=9020)) := by
  obtain ⟨s, _, area, eqn⟩ := complement_area lo ha tiled
  exact ⟨s, area, (bounded_iff N s lo hi).mp eqn⟩

#print axioms bounded_complement
#print axioms area_of_cover
#print axioms complement_area
#print axioms elliptic_iff
#print axioms bounded_iff
end W101Side140Area
