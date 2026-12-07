module

prelude
public import CollisionDivisors
public import Init.Data.List.Erase
public import Init.Data.List.Nat.Sum
public import Init.Data.List.Pairwise
public import Init.Data.List.Perm
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Omega
import Init.RCases

@[expose] public section

set_option autoImplicit false

namespace A154258.CollisionDivisors

/-- An actual diagonal collision has exactly an equal pair of gaps and a
center-square difference equal to the shift difference. The converse ensures
the normalized diagonal coordinates describe genuine collisions. -/
theorem diagonal_collision_iff {k k' v v' h h' : Int} (hv : 0 ≤ v) (hv' : 0 ≤ v') :
    (k ^ 2 - v ^ 2 + h = k' ^ 2 - v' ^ 2 + h' ∧ k' ^ 2 - k ^ 2 + h' - h = 0) ↔
      v' = v ∧ k' ^ 2 - k ^ 2 = h - h' := by
  constructor
  · rintro ⟨coll, diagonal⟩
    exact ⟨zero_difference hv hv' ((collision_difference coll).trans diagonal), by omega⟩
  · rintro ⟨eq, centers⟩
    rw [eq]
    constructor <;> omega

private theorem bounded_sum {α : Type} (f : α → Nat) (xs : List α) (T : Nat)
    (perItem : ∀ a ∈ xs, f a ≤ T) : (xs.map f).sum ≤ xs.length * T := by
  induction xs with
  | nil => exact Nat.le_of_eq (Nat.zero_mul T).symm
  | cons a xs ih =>
    have front := perItem a (List.mem_cons_self ..)
    have rest := ih (fun x hx => perItem x (List.mem_cons_of_mem _ hx))
    change f a + (xs.map f).sum ≤ (xs.length + 1) * T
    rw [Nat.succ_mul]
    omega

/-- A finite list of distinct integer centers in the inclusive interval
`[L,U]` has at most `(U-L).toNat+1` members. -/
theorem integer_window_count {L U : Int} (centers : List Int) (distinct : centers.Nodup)
    (bounds : ∀ k ∈ centers, L ≤ k ∧ k ≤ U) :
    centers.length ≤ (U - L).toNat + 1 := by
  let key (k : Int) := k - L
  let width := (U - L).toNat + 1
  have inj (a b : Int) (eq : key a = key b) : a = b := by
    change a - L = b - L at eq
    omega
  have distinctKeys : (centers.map key).Nodup :=
    List.Pairwise.map key (fun a b ne eq => ne (inj a b eq)) distinct
  have subset : centers.map key ⊆ (List.range width).map Int.ofNat := by
    intro y hy
    obtain ⟨k, hk, eq⟩ := List.mem_map.mp hy
    have bk := bounds k hk
    have inside : (k - L).toNat < width := by
      dsimp [width]
      omega
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr inside,
      (Int.toNat_of_nonneg (show 0 ≤ k - L by omega)).trans eq⟩
  simpa only [List.length_map, List.length_range] using distinctKeys.length_le_of_subset subset

/-- Count the normalized ordinary and diagonal parts of all ordered collisions
for one fixed distinct pair of shifts. The ordinary lists are indexed by their
first center. The diagonal list contains its ordered centers and common gap. -/
theorem fixed_shift_pair_collision_total {L U h h' : Int} (hL : 0 ≤ L) (shiftsNe : h ≠ h')
    (B T : Nat) (centers : List Int) (centersUnique : centers.Nodup)
    (window : ∀ k ∈ centers, L ≤ k ∧ k ≤ U)
    (ordinary : (k : Int) → List (OrdinaryTriple L k h h' (B : Int)))
    (ordinaryUnique : ∀ k ∈ centers, (ordinary k).Nodup)
    (diagonal : List (SquarePairs (h - h') × Fin (B + 1))) (diagonalUnique : diagonal.Nodup)
    (divisorBound : ∀ E : Int, E ≠ 0 → -((B : Int) ^ 2) ≤ E → E ≤ (B : Int) ^ 2 →
      (positiveDivisors E).length ≤ T) :
    (centers.map (fun k => (ordinary k).length)).sum + diagonal.length ≤
      ((U - L).toNat + 1) * (((2 * (B : Int) ^ 2 / (2 * L + 1)).toNat + 1) * T) +
      (positiveDivisors (h - h')).length * (B + 1) := by
  let M := ((2 * (B : Int) ^ 2 / (2 * L + 1)).toNat + 1) * T
  have per (k : Int) (hk : k ∈ centers) : (ordinary k).length ≤ M :=
    ordinary_collision_count hL (ordinary k) (ordinaryUnique k hk) T divisorBound
  have count := bounded_sum (fun k => (ordinary k).length) centers M per
  have total := Nat.le_trans count (Nat.mul_le_mul_right M (integer_window_count centers centersUnique window))
  have diag := diagonal_collision_count (E := h - h') (by omega) B diagonal diagonalUnique
  exact Nat.add_le_add total diag

/-- Sum over all ordered pairs of distinct values in a finite shift list.
Erasing the chosen first value leaves exactly `H-1` possible second values. -/
theorem ordered_shift_pair_total (shifts : List Int) (unique : shifts.Nodup)
    (cost : Int → Int → Nat) (K : Nat)
    (cap : ∀ h ∈ shifts, ∀ h' ∈ shifts, h ≠ h' → cost h h' ≤ K) :
    (shifts.map (fun h => ((shifts.erase h).map (cost h)).sum)).sum ≤
      shifts.length * ((shifts.length - 1) * K) := by
  apply bounded_sum
  intro h mem
  have each (h' : Int) (after : h' ∈ shifts.erase h) : cost h h' ≤ K := by
    apply cap h mem h' (List.mem_of_mem_erase after)
    intro eq
    subst h'
    exact unique.not_mem_erase after
  have total := bounded_sum (cost h) (shifts.erase h) K each
  rw [List.length_erase_of_mem mem] at total
  exact total

/-- Full finite collision estimate for ordered distinct shift values.
`T` bounds the divisor count of nonzero errors of magnitude at most `B²`,
and `D` bounds the divisor count of the nonzero shift differences. -/
theorem ordered_collision_total {L U : Int} (hL : 0 ≤ L) (B T D : Nat)
    (shifts centers : List Int) (shiftUnique : shifts.Nodup) (centerUnique : centers.Nodup)
    (window : ∀ k ∈ centers, L ≤ k ∧ k ≤ U)
    (ordinary : (h h' k : Int) → List (OrdinaryTriple L k h h' (B : Int)))
    (ordinaryUnique : ∀ h ∈ shifts, ∀ h' ∈ shifts, h ≠ h' →
      ∀ k ∈ centers, (ordinary h h' k).Nodup)
    (diagonal : (h h' : Int) → List (SquarePairs (h - h') × Fin (B + 1)))
    (diagonalUnique : ∀ h ∈ shifts, ∀ h' ∈ shifts, h ≠ h' → (diagonal h h').Nodup)
    (smallDivisors : ∀ E : Int, E ≠ 0 → -((B : Int) ^ 2) ≤ E → E ≤ (B : Int) ^ 2 →
      (positiveDivisors E).length ≤ T)
    (shiftDivisors : ∀ h ∈ shifts, ∀ h' ∈ shifts, h ≠ h' → (positiveDivisors (h - h')).length ≤ D) :
    let cost (h h' : Int) := (centers.map (fun k => (ordinary h h' k).length)).sum +
      (diagonal h h').length
    (shifts.map (fun h => ((shifts.erase h).map (cost h)).sum)).sum ≤
      shifts.length * ((shifts.length - 1) *
        (((U - L).toNat + 1) * (((2 * (B : Int) ^ 2 / (2 * L + 1)).toNat + 1) * T) +
          D * (B + 1))) := by
  dsimp only
  apply ordered_shift_pair_total shifts shiftUnique
  intro h mem h' mem' ne
  have pair := fixed_shift_pair_collision_total hL ne B T centers centerUnique window
    (ordinary h h') (ordinaryUnique h mem h' mem' ne) (diagonal h h') (diagonalUnique h mem h' mem' ne)
    smallDivisors
  exact Nat.le_trans pair
    (Nat.add_le_add_left (Nat.mul_le_mul_right (B + 1) (shiftDivisors h mem h' mem' ne)) _)

#print axioms diagonal_collision_iff
#print axioms fixed_shift_pair_collision_total
#print axioms ordered_shift_pair_total
#print axioms ordered_collision_total

end A154258.CollisionDivisors
