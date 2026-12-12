import SplitForestBound

/-!
# Normalization of a free prime-power supplier component

The concrete forest supplies its vertices, roots and exact successor
factorizations. The root-product identity and the strict ambient Euler cap
determine the total binary exponent; no dyadic mass or rank bound is assumed.

Mathematical argument: W154, PRIME-POWER-ROOTS.md and DYADIC-SUBTREE-TAIL.md.
Original forest/cancellation interfaces retain their existing attribution.
Formalization: sess-20261211-2258-08fc.
-/

namespace SupplierDyadic08fc

open Erdos1052.SplitForestDyadic

private theorem free_cancellation {bin : Nat → Nat}
    (F : OrdinaryForest bin (fun _ => 0)) :
    2 ^ (F.vertices.map bin).sum * F.vertices.prod =
      F.roots.prod * eulerNum F.vertices := by
  have zero_sum (xs : List Nat) : (xs.map (fun _ => 0)).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih
  simpa only [zero_sum, Nat.pow_zero, Nat.mul_one] using
    forestCancellation F.supplied F.factor

private theorem level_power (L q : Nat) (hq : 1 ≤ q) :
    2 ^ (L * q) = 2 ^ (L * (q - 1)) * 2 ^ L := by
  have exponent : L * (q - 1) + L = L * q := by
    simpa only [Nat.mul_add, Nat.mul_one] using
      congrArg (fun a : Nat => L * a) (Nat.sub_add_cancel hq)
  rw [← exponent, Nat.pow_add]

private theorem root_interval (X Y R : Nat) (hx : 1 ≤ X) (hy : 1 < Y)
    (identity : R * (X + 1) = Y * X + 1) : R < Y ∧ Y < 2 * R := by
  constructor
  · apply Nat.lt_of_not_ge
    intro hn
    have bound := Nat.mul_le_mul_right (X + 1) (show Y ≤ R by omega)
    rw [identity, Nat.mul_add, Nat.mul_one] at bound
    omega
  · have bound : Y * X < (2 * R) * X := calc
      Y * X < Y * X + 1 := Nat.lt_succ_self _
      _ = R * (X + 1) := identity.symm
      _ ≤ R * (2 * X) := Nat.mul_le_mul_left R (by omega)
      _ = (2 * R) * X := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right bound

/-- The root product and strict Euler cap determine the exact total binary
exponent of the actual free component. -/
theorem total_binary {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod) :
    (F.vertices.map bin).sum = L * (q - 1) := by
  have positive : 0 < F.vertices.prod :=
    List.prod_pos_iff_forall_pos_nat.mpr F.positive
  have root_positive : 0 < F.roots.prod := by
    apply Nat.pos_of_mul_pos_right (b := 2 ^ L + 1)
    rw [root_identity]
    exact Nat.succ_pos _
  have exponent_positive : 0 < L * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have power_big : 1 < 2 ^ (L * (q - 1)) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr exponent_positive
  have root_eq : F.roots.prod * (2 ^ L + 1) =
      2 ^ (L * (q - 1)) * 2 ^ L + 1 := by
    rw [root_identity, level_power L q (by omega)]
  obtain ⟨root_below, root_above⟩ := root_interval (2 ^ L)
    (2 ^ (L * (q - 1))) F.roots.prod (Nat.pow_pos (by decide)) power_big root_eq
  have cancellation := free_cancellation F
  have binary_above : F.roots.prod ≤ 2 ^ (F.vertices.map bin).sum := by
    apply Nat.le_of_mul_le_mul_right (c := F.vertices.prod) _ positive
    calc
      F.roots.prod * F.vertices.prod ≤ F.roots.prod * eulerNum F.vertices :=
        Nat.mul_le_mul_left F.roots.prod (eulerLower _)
      _ = 2 ^ (F.vertices.map bin).sum * F.vertices.prod := cancellation.symm
  have binary_below : 2 ^ (F.vertices.map bin).sum < 2 * F.roots.prod := by
    apply Nat.lt_of_mul_lt_mul_right (a := F.vertices.prod)
    calc
      2 ^ (F.vertices.map bin).sum * F.vertices.prod =
          F.roots.prod * eulerNum F.vertices := cancellation
      _ < F.roots.prod * (2 * F.vertices.prod) :=
        Nat.mul_lt_mul_of_pos_left euler_cap root_positive
      _ = (2 * F.roots.prod) * F.vertices.prod := by ac_rfl
  have first : 2 ^ (F.vertices.map bin).sum < 2 ^ (L * (q - 1) + 1) := calc
    _ < 2 * F.roots.prod := binary_below
    _ ≤ 2 * 2 ^ (L * (q - 1)) := Nat.mul_le_mul_left 2 (Nat.le_of_lt root_below)
    _ = _ := by rw [Nat.pow_succ]; ac_rfl
  have second : 2 ^ (L * (q - 1)) < 2 ^ ((F.vertices.map bin).sum + 1) := calc
    _ < 2 * F.roots.prod := root_above
    _ ≤ 2 * 2 ^ (F.vertices.map bin).sum := Nat.mul_le_mul_left 2 binary_above
    _ = _ := by rw [Nat.pow_succ]; ac_rfl
  have first_exponent := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp first
  have second_exponent := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp second
  omega

/-- The exact normalized Euler product, with all denominators cleared. -/
theorem normalized_cross {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod) :
    (2 ^ (L * q) + 1) * eulerNum F.vertices =
      2 ^ (L * (q - 1)) * (2 ^ L + 1) * F.vertices.prod := by
  have cancellation := free_cancellation F
  have exponent := total_binary F L q hL hq root_identity euler_cap
  calc
    _ = (F.roots.prod * (2 ^ L + 1)) * eulerNum F.vertices := by rw [root_identity]
    _ = (F.roots.prod * eulerNum F.vertices) * (2 ^ L + 1) := by ac_rfl
    _ = (2 ^ (F.vertices.map bin).sum * F.vertices.prod) * (2 ^ L + 1) := by
      rw [cancellation]
    _ = _ := by rw [exponent]; ac_rfl

/-- The free component has Euler weight strictly below 1 + 2⁻ᴸ. -/
theorem strict_euler_cap {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod) :
    2 ^ L * eulerNum F.vertices < (2 ^ L + 1) * F.vertices.prod := by
  have positive : 0 < eulerNum F.vertices :=
    Nat.lt_of_lt_of_le (List.prod_pos_iff_forall_pos_nat.mpr F.positive) (eulerLower _)
  have normalized := normalized_cross F L q hL hq root_identity euler_cap
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ (L * (q - 1)))
  calc
    (2 ^ L * eulerNum F.vertices) * 2 ^ (L * (q - 1)) =
        2 ^ (L * q) * eulerNum F.vertices := by
      rw [level_power L q (by omega)]
      ac_rfl
    _ < (2 ^ (L * q) + 1) * eulerNum F.vertices :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) positive
    _ = 2 ^ (L * (q - 1)) * (2 ^ L + 1) * F.vertices.prod := normalized
    _ = _ := by ac_rfl

/-- The genuine strict Euler cap excludes the spurious unit vertex allowed
by the bare forest data structure. -/
theorem vertex_gt_one {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod)
    (v : Nat) (member : v ∈ F.vertices) : 1 < v := by
  have positive := F.positive v member
  have bound := memberEuler member
  apply Nat.lt_of_not_ge
  intro hn
  have eq : v = 1 := by omega
  rw [eq] at bound
  simp only [Nat.one_mul] at bound
  omega

/-- Every actual vertex of the normalized free component exceeds its binary level. -/
theorem vertex_gt_level {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod)
    (v : Nat) (member : v ∈ F.vertices) : 2 ^ L < v := by
  have cap := strict_euler_cap F L q hL hq root_identity euler_cap
  have positive := F.positive v member
  have comparison : (2 ^ L * (v + 1)) * F.vertices.prod <
      (v * (2 ^ L + 1)) * F.vertices.prod := calc
    _ = 2 ^ L * ((v + 1) * F.vertices.prod) := by ac_rfl
    _ ≤ 2 ^ L * (v * eulerNum F.vertices) := Nat.mul_le_mul_left _ (memberEuler member)
    _ = v * (2 ^ L * eulerNum F.vertices) := by ac_rfl
    _ < v * ((2 ^ L + 1) * F.vertices.prod) := Nat.mul_lt_mul_of_pos_left cap positive
    _ = _ := by ac_rfl
  have small := Nat.lt_of_mul_lt_mul_right comparison
  simp only [Nat.mul_add, Nat.mul_one] at small
  rw [Nat.mul_comm v (2 ^ L)] at small
  omega

private theorem cubic_factor (X : Nat) (hx : 1 ≤ X) :
    (X ^ 2 - X + 1) * (X + 1) = X ^ 3 + 1 := by
  let C := X ^ 2 - X + 1
  have square : X ≤ X ^ 2 := calc
    X = X * 1 := by omega
    _ ≤ X * X := Nat.mul_le_mul_left X hx
    _ = X ^ 2 := (Nat.pow_two X).symm
  have add_identity : C + X = X ^ 2 + 1 := by
    dsimp [C]
    omega
  have expanded := congrArg (fun a : Nat => a * (X + 1)) add_identity
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at expanded
  rw [← Nat.pow_succ X 2, ← Nat.pow_two X] at expanded
  change C * X + X ^ 2 + (C + X) = X ^ 3 + X + (X ^ 2 + 1) at expanded
  have reduced : C * X + C = X ^ 3 + 1 := by omega
  simpa only [Nat.mul_add, Nat.mul_one] using reduced

private theorem root_threshold (X Y R : Nat) (hx : 1 ≤ X)
    (root_identity : R * (X + 1) = Y * X + 1) (power_lower : X ^ 2 ≤ Y) :
    X ^ 2 * R ≤ (X ^ 2 - X + 1) * Y := by
  apply Nat.le_of_mul_le_mul_right (c := X + 1) _ (Nat.succ_pos _)
  calc
    (X ^ 2 * R) * (X + 1) = X ^ 2 * (R * (X + 1)) := by ac_rfl
    _ = X ^ 2 * (Y * X + 1) := by rw [root_identity]
    _ = X ^ 3 * Y + X ^ 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_succ X 2]
      ac_rfl
    _ ≤ X ^ 3 * Y + Y := Nat.add_le_add_left power_lower _
    _ = (X ^ 3 + 1) * Y := by rw [Nat.add_mul, Nat.one_mul]
    _ = ((X ^ 2 - X + 1) * (X + 1)) * Y := by rw [cubic_factor X hx]
    _ = ((X ^ 2 - X + 1) * Y) * (X + 1) := by ac_rfl

private theorem root_threshold_strict (X Y R : Nat) (hx : 1 ≤ X)
    (root_identity : R * (X + 1) = Y * X + 1) (power_lower : X ^ 2 < Y) :
    X ^ 2 * R < (X ^ 2 - X + 1) * Y := by
  apply Nat.lt_of_mul_lt_mul_right (a := X + 1)
  calc
    (X ^ 2 * R) * (X + 1) = X ^ 2 * (R * (X + 1)) := by ac_rfl
    _ = X ^ 2 * (Y * X + 1) := by rw [root_identity]
    _ = X ^ 3 * Y + X ^ 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_succ X 2]
      ac_rfl
    _ < X ^ 3 * Y + Y := Nat.add_lt_add_left power_lower _
    _ = (X ^ 3 + 1) * Y := by rw [Nat.add_mul, Nat.one_mul]
    _ = ((X ^ 2 - X + 1) * (X + 1)) * Y := by rw [cubic_factor X hx]
    _ = ((X ^ 2 - X + 1) * Y) * (X + 1) := by ac_rfl

/-- The normalized component supplies the exact lower-threshold inequality
needed after the mass telescope, with all denominators cleared. -/
theorem threshold_cross {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod) :
    (2 ^ L) ^ 2 * F.vertices.prod ≤
      ((2 ^ L) ^ 2 - 2 ^ L + 1) * eulerNum F.vertices := by
  have root_positive : 0 < F.roots.prod := by
    apply Nat.pos_of_mul_pos_right (b := 2 ^ L + 1)
    rw [root_identity]
    exact Nat.succ_pos _
  have root_eq : F.roots.prod * (2 ^ L + 1) =
      2 ^ (L * (q - 1)) * 2 ^ L + 1 := by
    rw [root_identity, level_power L q (by omega)]
  have power_lower : (2 ^ L) ^ 2 ≤ 2 ^ (L * (q - 1)) := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L (by omega))
  have coefficient := root_threshold (2 ^ L) (2 ^ (L * (q - 1))) F.roots.prod
    (Nat.pow_pos (by decide)) root_eq power_lower
  have cancellation := free_cancellation F
  rw [total_binary F L q hL hq root_identity euler_cap] at cancellation
  apply Nat.le_of_mul_le_mul_right (c := F.roots.prod) _ root_positive
  calc
    ((2 ^ L) ^ 2 * F.vertices.prod) * F.roots.prod =
        ((2 ^ L) ^ 2 * F.roots.prod) * F.vertices.prod := by ac_rfl
    _ ≤ (((2 ^ L) ^ 2 - 2 ^ L + 1) * 2 ^ (L * (q - 1))) * F.vertices.prod :=
      Nat.mul_le_mul_right F.vertices.prod coefficient
    _ = ((2 ^ L) ^ 2 - 2 ^ L + 1) * (2 ^ (L * (q - 1)) * F.vertices.prod) := by ac_rfl
    _ = ((2 ^ L) ^ 2 - 2 ^ L + 1) * (F.roots.prod * eulerNum F.vertices) := by
      rw [cancellation]
    _ = (((2 ^ L) ^ 2 - 2 ^ L + 1) * eulerNum F.vertices) * F.roots.prod := by ac_rfl

/-- For odd prime indices at least five, the lower-threshold comparison is strict. -/
theorem threshold_cross_strict {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (L q : Nat) (hL : 2 ≤ L) (hq : 5 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod) :
    (2 ^ L) ^ 2 * F.vertices.prod <
      ((2 ^ L) ^ 2 - 2 ^ L + 1) * eulerNum F.vertices := by
  have root_eq : F.roots.prod * (2 ^ L + 1) =
      2 ^ (L * (q - 1)) * 2 ^ L + 1 := by
    rw [root_identity, level_power L q (by omega)]
  have power_lower : (2 ^ L) ^ 2 < 2 ^ (L * (q - 1)) := by
    rw [← Nat.pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have coefficient := root_threshold_strict (2 ^ L) (2 ^ (L * (q - 1))) F.roots.prod
    (Nat.pow_pos (by decide)) root_eq power_lower
  have cancellation := free_cancellation F
  rw [total_binary F L q hL (by omega) root_identity euler_cap] at cancellation
  have positive : 0 < F.vertices.prod :=
    List.prod_pos_iff_forall_pos_nat.mpr F.positive
  apply Nat.lt_of_mul_lt_mul_right (a := F.roots.prod)
  calc
    ((2 ^ L) ^ 2 * F.vertices.prod) * F.roots.prod =
        ((2 ^ L) ^ 2 * F.roots.prod) * F.vertices.prod := by ac_rfl
    _ < (((2 ^ L) ^ 2 - 2 ^ L + 1) * 2 ^ (L * (q - 1))) * F.vertices.prod :=
      Nat.mul_lt_mul_of_pos_right coefficient positive
    _ = ((2 ^ L) ^ 2 - 2 ^ L + 1) * (2 ^ (L * (q - 1)) * F.vertices.prod) := by ac_rfl
    _ = ((2 ^ L) ^ 2 - 2 ^ L + 1) * (F.roots.prod * eulerNum F.vertices) := by
      rw [cancellation]
    _ = (((2 ^ L) ^ 2 - 2 ^ L + 1) * eulerNum F.vertices) * F.roots.prod := by ac_rfl

end SupplierDyadic08fc
