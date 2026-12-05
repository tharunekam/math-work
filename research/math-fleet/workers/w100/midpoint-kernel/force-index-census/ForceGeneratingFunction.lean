import Init.Data.Rat.Lemmas
import ForceIndexCensus

namespace EuclideanMidpointRigidity.Jet.ForceCensus
universe u v

private theorem power_add (q : Rat) (i j : Nat) : q^(i+j) = q^i * q^j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Nat.add_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem sum_mul_right {α : Type u} (l : List α) (f : α → Rat) (b : Rat) :
    (l.map fun a ↦ f a * b).sum = (l.map f).sum * b := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Rat.add_mul]

private theorem sum_mul_left {α : Type u} (l : List α) (f : α → Rat) (b : Rat) :
    (l.map fun a ↦ b * f a).sum = b * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Rat.mul_add]

private theorem sum_flat_map {α : Type u} {β : Type v} (l : List α) (f : α → List β)
    (g : β → Rat) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

noncomputable def inputWeight (q : Rat) (m : Nat) := ((positiveOrders m).map fun i ↦ q^i).sum

/-- Sum over all k independently chosen positive input degrees. -/
theorem box_weight (q : Rat) (m k : Nat) :
    ((boundedChoices m k).map fun ds ↦ q^ds.sum).sum = (inputWeight q m)^k := by
  induction k with
  | zero => simp [boundedChoices, choices, Rat.add_zero]
  | succ k ih =>
    change ((((positiveOrders m).flatMap fun i ↦ (boundedChoices m k).map (i::·)).map
      (fun ds ↦ q^ds.sum)).sum) = _
    rw [sum_flat_map]
    simp only [List.map_map, Function.comp_def, List.sum_cons, power_add, sum_mul_left, ih]
    rw [sum_mul_right]
    simp only [Rat.pow_one]
    exact Rat.mul_comm _ _

/-- The generating polynomial of the entire Taylor-force enumeration, for
all input and arity caps and every rational argument. -/
theorem force_generating_function (q : Rat) (m arity : Nat) :
    ((forceIndices m arity).map fun a ↦ q^a.2.sum).sum =
      ((List.range (arity+1)).map fun s ↦ (inputWeight q m)^(s+2)).sum := by
  rw [forceIndices_eq, sum_flat_map]
  simp only [List.map_map, Function.comp_def, box_weight]

noncomputable def selectedWeight {α : Type u} (degree : α → Nat) (q : Rat) (p : Nat → Bool)
    (l : List α) := (l.map fun x ↦ if p (degree x) then q^(degree x) else 0).sum

theorem weight_at_degree {α : Type u} (degree : α → Nat) (q : Rat) (k : Nat) (l : List α) :
    selectedWeight degree q (fun i ↦ decide (i=k)) l =
      (l.countP (fun x ↦ decide (degree x=k)) : Rat) * q^k := by
  induction l with
  | nil => simp [selectedWeight, Rat.zero_mul]
  | cons x xs ih =>
    change (if decide (degree x=k) then q^(degree x) else 0) +
      selectedWeight degree q (fun i ↦ decide (i=k)) xs = _
    rw [ih, List.countP_cons]
    by_cases h : degree x = k
    · simp [h, Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul, Rat.add_comm]
    · simp [h, Rat.zero_add]

theorem weight_split {α : Type u} (degree : α → Nat) (q : Rat) (n : Nat) (l : List α) :
    selectedWeight degree q (fun i ↦ decide (i≤n)) l +
      selectedWeight degree q (fun i ↦ decide (n<i)) l = (l.map fun a ↦ q^(degree a)).sum := by
  induction l with
  | nil => simp [selectedWeight, Rat.zero_add]
  | cons x xs ih =>
    change ((if decide (degree x ≤ n) then q^(degree x) else 0) +
        selectedWeight degree q (fun i ↦ decide (i≤n)) xs) +
      ((if decide (n < degree x) then q^(degree x) else 0) +
        selectedWeight degree q (fun i ↦ decide (n<i)) xs) = q^(degree x) + (xs.map (fun a ↦ q^(degree a))).sum
    by_cases h : degree x ≤ n
    · have hn : ¬n < degree x := by omega
      simpa [h, hn, Rat.zero_add, Rat.add_assoc] using congrArg (fun v : Rat ↦ q^(degree x)+v) ih
    · have hn : n < degree x := by omega
      simpa [h, hn, Rat.zero_add, Rat.add_left_comm] using congrArg (fun v : Rat ↦ q^(degree x)+v) ih

theorem weight_below_step {α : Type u} (degree : α → Nat) (q : Rat) (n : Nat) (l : List α) :
    selectedWeight degree q (fun i ↦ decide (i≤n+1)) l =
      selectedWeight degree q (fun i ↦ decide (i≤n)) l +
      selectedWeight degree q (fun i ↦ decide (i=n+1)) l := by
  induction l with
  | nil => simp [selectedWeight, Rat.zero_add]
  | cons x xs ih =>
    change (if decide (degree x ≤ n+1) then q^(degree x) else 0) +
        selectedWeight degree q (fun i ↦ decide (i≤n+1)) xs =
      ((if decide (degree x ≤ n) then q^(degree x) else 0) +
        selectedWeight degree q (fun i ↦ decide (i≤n)) xs) +
      ((if decide (degree x = n+1) then q^(degree x) else 0) +
        selectedWeight degree q (fun i ↦ decide (i=n+1)) xs)
    rw [ih]
    by_cases hlo : degree x ≤ n
    · have hle : degree x ≤ n+1 := by omega
      have hne : degree x ≠ n+1 := by omega
      simp [hlo, hle, hne, Rat.zero_add, Rat.add_assoc]
    · by_cases he : degree x = n+1
      · simp [he, show ¬n+1≤n by omega, Rat.zero_add, Rat.add_left_comm]
      · have hhi : ¬degree x ≤ n+1 := by omega
        simp [hlo, he, hhi, Rat.zero_add]

/-- The weighted low-degree terms have the exact composition multiplicities
at every order for which the box and arity cutoffs admit all compositions. -/
theorem weighted_cutoff (q : Rat) (m arity n : Nat) (hm : n≤m) (ha : n≤arity+2) :
    selectedWeight (fun a : Nat × List Nat ↦ a.2.sum) q (fun i ↦ decide (i≤n)) (forceIndices m arity) =
      ((List.range n).map fun j ↦ ((2^j-1 : Nat) : Rat) * q^(j+1)).sum := by
  induction n with
  | zero =>
    simp only [Nat.le_zero, weight_at_degree, List.range_zero, List.map_nil, List.sum_nil]
    have h := cutoff_closed_form m arity 0 hm ha
    simp only [Nat.le_zero, Nat.zero_add, Nat.pow_zero] at h
    have hz : (forceIndices m arity).countP (fun a ↦ decide (a.2.sum=0)) = 0 := by omega
    rw [hz, Rat.natCast_ofNat, Rat.zero_mul]
  | succ n ih =>
    have h := exact_degree_closed_form m arity n hm ha
    have hn : (forceIndices m arity).countP (fun a ↦ decide (a.2.sum=n+1)) = 2^n-1 := by omega
    rw [weight_below_step, ih (by omega) (by omega), weight_at_degree, hn,
      List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_singleton]

theorem force_remainder_polynomial (q : Rat) (m arity n : Nat) (hm : n≤m) (ha : n≤arity+2) :
    ((List.range n).map fun j ↦ ((2^j-1 : Nat) : Rat) * q^(j+1)).sum +
      selectedWeight (fun a : Nat × List Nat ↦ a.2.sum) q (fun i ↦ decide (n<i)) (forceIndices m arity) =
      ((List.range (arity+1)).map fun s ↦ (inputWeight q m)^(s+2)).sum := by
  rw [← weighted_cutoff q m arity n hm ha, weight_split, force_generating_function]

theorem sixth_remainder_polynomial (q : Rat) :
    (q^2 + 3*q^3 + 7*q^4 + 15*q^5 + 31*q^6) +
      selectedWeight (fun a : Nat × List Nat ↦ a.2.sum) q (fun i ↦ decide (6<i)) (forceIndices 6 4) =
      (inputWeight q 6)^2 + (inputWeight q 6)^3 + (inputWeight q 6)^4 +
        (inputWeight q 6)^5 + (inputWeight q 6)^6 := by
  have h := force_remainder_polynomial q 6 4 6 (by decide) (by decide)
  change ((0:Rat)*q^1 + (1*q^2 + (3*q^3 + (7*q^4 + (15*q^5 + (31*q^6+0)))))) +
      selectedWeight (fun a : Nat × List Nat ↦ a.2.sum) q (fun i ↦ decide (6<i)) (forceIndices 6 4) =
      (inputWeight q 6)^2 + ((inputWeight q 6)^3 + ((inputWeight q 6)^4 +
        ((inputWeight q 6)^5 + ((inputWeight q 6)^6+0)))) at h
  simpa only [Rat.zero_mul, Rat.one_mul, Rat.zero_add, Rat.add_zero, Rat.add_assoc] using h

private theorem power_le_one (q : Rat) (hq : 0≤q) (h1 : q≤1) (n : Nat) : q^n ≤ 1 := by
  induction n with
  | zero => simpa only [Rat.pow_zero] using (Rat.le_refl (a := 1))
  | succ n ih =>
    rw [Rat.pow_succ]
    have t := Rat.mul_le_mul_of_nonneg_right ih hq
    rw [Rat.one_mul] at t
    exact Rat.le_trans t h1

private theorem power_decreasing (q : Rat) (hq : 0≤q) (h1 : q≤1) (n m : Nat) (h : n≤m) :
    q^m ≤ q^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [power_add]
  simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (power_le_one q hq h1 k) (Rat.pow_nonneg (n:=n) hq)

theorem tail_weight_bound {α : Type u} (degree : α → Nat) (q : Rat) (hq : 0≤q) (h1 : q≤1)
    (n : Nat) (l : List α) :
    selectedWeight degree q (fun k ↦ decide (n<k)) l ≤
      (l.countP (fun a ↦ decide (n<degree a)) : Rat) * q^(n+1) := by
  induction l with
  | nil => simp [selectedWeight, Rat.zero_mul]
  | cons x xs ih =>
    change (if decide (n<degree x) then q^(degree x) else 0) +
      selectedWeight degree q (fun k ↦ decide (n<k)) xs ≤ _
    rw [List.countP_cons]
    by_cases h : n<degree x
    · simp only [h, decide_true, if_true, Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul]
      have hpow := power_decreasing q hq h1 (n+1) (degree x) (by omega)
      have head := (Rat.add_le_add_right (c := selectedWeight degree q (fun k ↦ decide (n<k)) xs)).mpr hpow
      have tail := (Rat.add_le_add_left (c := q^(n+1))).mpr ih
      exact Rat.le_trans head (by simpa only [Rat.add_comm] using tail)
    · simpa [h, Rat.zero_add] using ih

theorem sixth_tail_weight_bound (q : Rat) (hq : 0≤q) (h1 : q≤1) :
    selectedWeight (fun a : Nat × List Nat ↦ a.2.sum) q (fun i ↦ decide (6<i)) (forceIndices 6 4) ≤
      55923*q^7 := by
  simpa only [sixth_high, Rat.natCast_ofNat] using
    tail_weight_bound (fun a : Nat × List Nat ↦ a.2.sum) q hq h1 6 (forceIndices 6 4)

end EuclideanMidpointRigidity.Jet.ForceCensus
