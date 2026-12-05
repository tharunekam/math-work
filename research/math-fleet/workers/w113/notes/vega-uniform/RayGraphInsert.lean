import RayEndpointCounts
import RayMaskBits

open scoped BigOperators
namespace VegaRayPolicies
noncomputable section
open GraphCounts (V tag point upperNat statistics)
open VegaC00Primitive (bit capacity0 choose both edge)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-- The seven physical counts for the actual selected bits, in original coordinate order. -/
def maskCounts (m : Nat) (p : V) : Counts :=
  statistics (VegaRayEndpoint.highFull (fun j => bit m j.val))
             (VegaRayEndpoint.lowFull (fun j => bit m j.val)) p

private def selectedClass (m k : Nat) (j : V) : Nat :=
  if bit m j.val then (if capacity0 j.val = k then 1 else 0) else 0

private theorem sum_fin (n : Nat) (f : Nat → Nat) :
    (∑ j : Fin n, f j.val) = VegaC00Primitive.tabulateSum n f := by
  induction n with
  | zero => simp [VegaC00Primitive.tabulateSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin n, f j.val) + f n = VegaC00Primitive.tabulateSum n f + f n
    rw [ih]

private theorem add_left (x y z : V → Nat) :
    upperNat (x+y) z = upperNat x z + upperNat y z := by
  simp only [upperNat, Pi.add_apply, Nat.mul_add, Nat.add_mul, Finset.sum_add_distrib]

private theorem add_right (x y z : V → Nat) :
    upperNat x (y+z) = upperNat x y + upperNat x z := by
  simp only [upperNat, Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]

private theorem point_left (i : V) (x : V → Nat) :
    upperNat (point i) x = ∑ j : V, tag i j * x j := by
  calc
    _ = ∑ j : V, tag i j * point i i * x j := by
      unfold upperNat
      apply Finset.sum_eq_single i
      · intro k _ hk
        simp [point, hk]
      · simp
    _ = _ := by simp [point]

private theorem point_right (x : V → Nat) (i : V) :
    upperNat x (point i) = ∑ j : V, tag j i * x j := by
  unfold upperNat
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = tag k i * x k * point i i := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        simp [point, hj]
      · simp
    _ = _ := by simp [point]

private theorem point_pair (i j : V) : upperNat (point i) (point j) = tag i j := by
  rw [point_left]
  calc
    _ = tag i j * point j j := by
      apply Finset.sum_eq_single j
      · intro k _ hk
        simp [point, hk]
      · simp
    _ = _ := by simp [point]

private theorem point_sum (i : V) : (∑ j : V, point i j) = 1 := by simp [point]

/-- This is the only finite graph comparison: 169 original pairs, independent of all masks. -/
private theorem tag_pair : ∀ i j : V, tag i j + tag j i = choose (edge i.val j.val) 1 := by
  decide +kernel

private theorem classes : ∀ i : V, capacity0 i.val = 0 ∨ capacity0 i.val = 1 := by decide +kernel

private theorem select_chosen (s : Bool) (n k : Nat) :
    (if s then (if n = k then 1 else 0) else 0) = choose (both s (Nat.beq n k)) 1 := by
  by_cases he : n = k
  · subst k
    cases s <;> simp [both, choose, Nat.beq_refl]
  · have hfalse : Nat.beq n k = false := by
      cases hb : Nat.beq n k with
      | false => rfl
      | true => exact (he (Nat.eq_of_beq_eq_true hb)).elim
    cases s <;> simp [both, choose, hfalse, he]

private theorem product_chosen (s a c : Bool) :
    choose a 1 * choose (both s c) 1 = choose (both s (both a c)) 1 := by
  cases s <;> cases a <;> cases c <;> rfl

private theorem physical_neighbors (m k : Nat) (i : V) :
    upperNat (point i) (selectedClass m k) + upperNat (selectedClass m k) (point i) =
      selectedNeighbors i.val m k := by
  rw [point_left, point_right, ← Finset.sum_add_distrib]
  unfold selectedNeighbors
  rw [← sum_fin]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Nat.add_mul, tag_pair]
  unfold selectedClass
  rw [select_chosen]
  exact product_chosen _ _ _

private theorem class_update (m k : Nat) (i : V) (high : 2^(i.val+1) ∣ m) :
    selectedClass (m+2^i.val) k = if capacity0 i.val = k then selectedClass m k + point i
      else selectedClass m k := by
  funext j
  by_cases hj : j = i
  · subst j
    have hclear := MaskBits.lower_bit_clear m i.val high
    by_cases hk : capacity0 i.val = k <;>
      simp [selectedClass, MaskBits.insert_bits m i.val i.val high, hclear, hk, point, Pi.add_apply]
  · have hne : i.val ≠ j.val := fun e => hj ((Fin.ext e).symm)
    by_cases hk : capacity0 i.val = k <;>
      simp [selectedClass, MaskBits.insert_bits m i.val j.val high, hne, hk, point, hj, Pi.add_apply]

private theorem counts_congr {a b c d e f g a' b' c' d' e' f' g' : Nat}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (he : e = e') (hf : f = f') (hg : g = g') :
    Counts.mk a b c d e f g = Counts.mk a' b' c' d' e' f' g' :=
  match ha, hb, hc, hd, he, hf, hg with
  | rfl, rfl, rfl, rfl, rfl, rfl, rfl => rfl

/-- Adding one previously absent original vertex has exactly the seven count increments
used by the descending certificate. This identity also holds when that vertex is the pivot. -/
theorem maskCounts_insert (m : Nat) (p i : V) (high : 2^(i.val+1) ∣ m) :
    maskCounts (m+2^i.val) p = insert (maskCounts m p) p.val i.val m := by
  change statistics (selectedClass (m+2^i.val) 1) (selectedClass (m+2^i.val) 0) p =
    insert (statistics (selectedClass m 1) (selectedClass m 0) p) p.val i.val m
  have nh := physical_neighbors m 1 i
  have nl := physical_neighbors m 0 i
  have pp : upperNat (point i) (point i) = 0 := by rw [point_pair]; simp [tag]
  have pe : upperNat (point p) (point i) + upperNat (point i) (point p) = choose (edge i.val p.val) 1 := by
    rw [point_pair, point_pair, Nat.add_comm]
    exact tag_pair i p
  rw [class_update m 1 i high, class_update m 0 i high]
  rcases classes i with hc | hc <;>
    simp [hc, insert, statistics, add_left, add_right, Pi.add_apply, Finset.sum_add_distrib,
      point_sum, pp] <;>
    (first | apply counts_congr | skip) <;> (repeat' apply And.intro) <;> omega

end
end VegaRayPolicies
#print axioms VegaRayPolicies.maskCounts_insert
