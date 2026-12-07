prelude
import Init.Omega
import Init.Data.List.Count
import Init.Data.List.Perm
import Init.Data.List.Range
import Init.Data.Nat.Lemmas

namespace Erdos101.MidpointPacking

private def total (keys : List K) (f : K → Nat) : Nat :=
  match keys with
  | [] => 0
  | k :: rest => f k + total rest f

private theorem total_cons_count [DecidableEq K] (v : K) (values keys : List K) :
    total keys (fun k => (v :: values).count k) =
      total keys (fun k => values.count k) + keys.count v := by
  induction keys with
  | nil => simp [total]
  | cons k rest ih =>
    by_cases h : k = v
    · subst k
      simp [total, ih]
      omega
    · have h' := Ne.symm h
      simp [total, ih, h, h']
      omega

private theorem covered_length [DecidableEq K] (values keys : List K)
    (h : ∀ v ∈ values, v ∈ keys) :
    values.length ≤ total keys (fun k => values.count k) := by
  induction values with
  | nil => simp
  | cons v rest ih =>
    have hin : v ∈ keys := h v (by simp)
    have hrest := ih (fun z hz => h z (by simp [hz]))
    have hpos := List.count_pos_iff.mpr hin
    rw [total_cons_count, List.length_cons]
    omega

private theorem total_bound (keys : List K) (f : K → Nat) (cap : Nat)
    (h : ∀ k ∈ keys, f k ≤ cap) : total keys f ≤ keys.length * cap := by
  induction keys with
  | nil => simp [total]
  | cons k rest ih =>
    have hk := h k (by simp)
    have hrest := ih (fun z hz => h z (by simp [hz]))
    simp only [total, List.length_cons, Nat.succ_mul]
    omega

/-- A list mapped to a finite set of keys has length bounded by the number of
keys times the maximum multiplicity, even if the key list contains duplicates. -/
theorem bounded_fibers [DecidableEq K] (values keys : List K) (cap : Nat)
    (hcovered : ∀ v ∈ values, v ∈ keys)
    (hcap : ∀ k ∈ keys, values.count k ≤ cap) :
    values.length ≤ keys.length * cap :=
  Nat.le_trans (covered_length values keys hcovered)
    (total_bound keys _ cap hcap)

private theorem map_nodup_on (xs : List A) (f : A → B) (h : xs.Nodup)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hx.2 (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb]))⟩
    intro hm
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
    have hax := hinj a (by simp [ha]) x (by simp) heq
    exact hx.1 (hax ▸ ha)

/-- A refinement with too few residue classes has two distinct representatives
with equal residue. -/
theorem residue_collision (xs : List A) (residue : A → K) (classes : List K)
    (h : xs.Nodup) (hcovered : ∀ a ∈ xs, residue a ∈ classes)
    (hsmall : classes.length < xs.length) :
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ residue a = residue b := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hinj : ∀ a ∈ xs, ∀ b ∈ xs, residue a = residue b → a = b := by
    intro a ha b hb heq
    exact Classical.byContradiction (fun hab => hnone ⟨a, ha, b, hb, hab, heq⟩)
  have hlen := (map_nodup_on xs residue h hinj).length_le_of_subset (l₂ := classes) (by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact hcovered a ha)
  simp only [List.length_map] at hlen
  omega

private def rows (reps : List A) (indices : List J) (mid : A → J → P) : List P :=
  reps.flatMap (fun s => indices.map (mid s))

private theorem rows_length (reps : List A) (indices : List J) (mid : A → J → P) :
    (rows reps indices mid).length = reps.length * indices.length := by
  induction reps with
  | nil => simp [rows]
  | cons s rest ih =>
    simp only [rows, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul] at *
    omega

private theorem rows_count [DecidableEq P] (reps : List A) (indices : List J)
    (mid : A → J → P) (y : P)
    (hrow : ∀ s ∈ reps, (indices.map (mid s)).Nodup) :
    (rows reps indices mid).count y =
      (reps.filter (fun s => decide (y ∈ indices.map (mid s)))).length := by
  induction reps with
  | nil => simp [rows]
  | cons s rest ih =>
    have hs := hrow s (by simp)
    have hr := ih (fun a ha => hrow a (by simp [ha]))
    change ((indices.map (mid s)) ++ rows rest indices mid).count y = _
    rw [List.count_append, hs.count, hr]
    rw [List.filter_cons]
    by_cases hy : y ∈ indices.map (mid s) <;> simp [hy] <;> omega

/-- Distinct row values and a reflected line of at most four representatives
per midpoint imply the packing inequality. The row index can be any finite type. -/
theorem midpoint_packing [DecidableEq P] (reps : List A) (indices : List J)
    (carrier : List P) (mid : A → J → P) (hreps : reps.Nodup)
    (hrow : ∀ s ∈ reps, (indices.map (mid s)).Nodup)
    (hmid : ∀ s ∈ reps, ∀ j ∈ indices, mid s j ∈ carrier)
    (hreflect : ∀ y ∈ carrier, ∃ onLine : List A, onLine.length ≤ 4 ∧
      ∀ s ∈ reps, ∀ j ∈ indices, mid s j = y → s ∈ onLine) :
    reps.length * indices.length ≤ 4 * carrier.length := by
  have hbounded := bounded_fibers (rows reps indices mid) carrier 4 (by
    intro y hy
    obtain ⟨s, hs, hrowmem⟩ := List.mem_flatMap.mp hy
    obtain ⟨j, hjmem, hvalue⟩ := List.mem_map.mp hrowmem
    exact hvalue ▸ hmid s hs j hjmem) (by
    intro y hy
    obtain ⟨onLine, hlen, hline⟩ := hreflect y hy
    rw [rows_count reps indices mid y hrow]
    apply Nat.le_trans _ hlen
    apply (List.Nodup.sublist (List.filter_sublist (p := fun s => decide
      (y ∈ indices.map (mid s)))) hreps).length_le_of_subset
    intro s hs
    have hf := List.mem_filter.mp hs
    have hm : y ∈ indices.map (mid s) := of_decide_eq_true hf.2
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hm
    exact hline s hf.1 j hj heq)
  rw [rows_length, Nat.mul_comm carrier.length] at hbounded
  exact hbounded

private theorem map_count_eq [DecidableEq K] (reps : List A) (color : A → K)
    (k : K) : (reps.map color).count k =
      (reps.filter (fun s => decide (color s = k))).length := by
  induction reps with
  | nil => simp
  | cons s rest ih =>
    by_cases h : color s = k <;> simp [h, ih, Nat.add_comm]

private theorem largest_mem (keys : List K) (hne : keys ≠ []) (f : K → Nat) :
    ∃ k ∈ keys, ∀ j ∈ keys, f j ≤ f k := by
  induction keys with
  | nil => contradiction
  | cons k ks ih =>
    by_cases h : ks = []
    · subst ks
      refine ⟨k, by simp, ?_⟩
      intro j hj
      have hjk : j = k := by simpa using hj
      subst j
      exact Nat.le_refl _
    · obtain ⟨v, hv, hmax⟩ := ih h
      by_cases hkv : f k ≤ f v
      · refine ⟨v, by simp [hv], ?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hrest
        · exact hkv
        · exact hmax _ hrest
      · refine ⟨k, by simp, ?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hrest
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax _ hrest) (by omega)

/-- The densest represented parity class has size at least the average. -/
theorem largest_parity [DecidableEq K] (reps : List A) (keys : List K)
    (color : A → K) (hne : keys ≠ []) (hcov : ∀ s ∈ reps, color s ∈ keys) :
    ∃ k ∈ keys, reps.length ≤
      keys.length * (reps.filter (fun s => decide (color s = k))).length := by
  obtain ⟨k, hk, hmax⟩ := largest_mem keys hne (fun j => (reps.map color).count j)
  refine ⟨k, hk, ?_⟩
  have hlen := bounded_fibers (reps.map color) keys _ (by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
    exact hcov _ hs) hmax
  simpa only [List.length_map, map_count_eq] using hlen

/-- Geometric input for a pair of congruent representatives. The midpoint
images of the lattice segment remain in the carrier, are distinct in each row,
and representatives meeting one fiber belong to a reflected four-point line. -/
structure SegmentWitness (E : List A) (carrier : List P) (m : Nat) where
  mid : A → Nat → P
  row : ∀ s ∈ E, ((List.range (m + 1)).map (mid s)).Nodup
  closed : ∀ s ∈ E, ∀ j ∈ List.range (m + 1), mid s j ∈ carrier
  reflected : ∀ y ∈ carrier, ∃ onLine : List A, onLine.length ≤ 4 ∧
    ∀ s ∈ E, ∀ j ∈ List.range (m + 1), mid s j = y → s ∈ onLine

/-- The discrete midpoint argument, with distinct parity and refinement
certificates and an explicit geometric segment witness for a collided pair. -/
theorem convex_packing [DecidableEq C] [DecidableEq P]
    (reps : List A) (carrier : List P) (rank m : Nat) (parity : A → C)
    (parities : List C) (residue : A → K) (classes : C → List K)
    (hreps : reps.Nodup)
    (hpcard : parities.length = 2 ^ rank)
    (hpcover : ∀ a ∈ reps, parity a ∈ parities)
    (hrcard : ∀ c ∈ parities, (classes c).length ≤ m ^ rank)
    (hrcover : ∀ a ∈ reps, residue a ∈ classes (parity a))
    (hsize : 2 ^ rank * (4 * carrier.length) ≤ m * reps.length)
    (hsegment : ∀ c ∈ parities, let E := reps.filter (fun s => decide (parity s = c))
      ∀ a ∈ E, ∀ b ∈ E, a ≠ b → residue a = residue b →
        Nonempty (SegmentWitness E carrier m)) :
    reps.length ≤ 2 ^ rank * m ^ rank := by
  have hpos : 0 < 2 ^ rank := Nat.pow_pos (by decide)
  have hne : parities ≠ [] := by
    intro h
    simp [h] at hpcard
    omega
  obtain ⟨c, hc, hbig⟩ := largest_parity reps parities parity hne hpcover
  let E := reps.filter (fun s => decide (parity s = c))
  change reps.length ≤ parities.length * E.length at hbig
  rw [hpcard] at hbig
  have he : E.Nodup := hreps.sublist (List.filter_sublist ..)
  suffices h : E.length ≤ m ^ rank from Nat.le_trans hbig (Nat.mul_le_mul_left _ h)
  apply Classical.byContradiction
  intro hlarge
  have hf : ∀ a ∈ E, residue a ∈ classes c := by
    intro a ha
    have hw := List.mem_filter.mp ha
    have hsame : parity a = c := of_decide_eq_true hw.2
    exact hsame ▸ hrcover a hw.1
  obtain ⟨a, ha, b, hb, hab, hr⟩ := residue_collision E residue (classes c) he hf
    (Nat.lt_of_le_of_lt (hrcard c hc) (by omega))
  obtain ⟨w⟩ := hsegment c hc a ha b hb hab hr
  have hp := midpoint_packing E (List.range (m + 1)) carrier w.mid he w.row w.closed w.reflected
  rw [List.length_range, Nat.mul_succ] at hp
  have hscaled : 2 ^ rank * (4 * carrier.length) ≤ 2 ^ rank * (E.length * m) := by
    calc
      _ ≤ m * reps.length := hsize
      _ ≤ m * (2 ^ rank * E.length) := Nat.mul_le_mul_left _ hbig
      _ = _ := by rw [Nat.mul_left_comm m, Nat.mul_comm m E.length]
  have hl := Nat.le_of_mul_le_mul_left hscaled hpos
  omega

#print axioms bounded_fibers
#print axioms residue_collision
#print axioms midpoint_packing
#print axioms largest_parity
#print axioms convex_packing

end Erdos101.MidpointPacking
