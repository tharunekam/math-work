import FleetHelpers.SevenCertificate

namespace FleetHelpers.SevenCertificate
open FleetHelpers.DualCertificate

private def atD (l : List Int) (i : Nat) := l[i]?.getD 0

private theorem dot_entry (x : List Int) (i : Nat) (v : Int) :
    dot x (entry i v) = atD x i * v := by
  induction x generalizing i with
  | nil => simp [dot, atD]
  | cons x xs ih =>
    cases i with
    | zero => cases xs <;> simp [dot, entry, atD]
    | succ i => simpa [entry, List.replicate_succ, dot, atD] using ih i

private theorem dot_nonneg (x a : List Int)
    (hx : ∀ v ∈ x, 0 ≤ v) (ha : ∀ v ∈ a, 0 ≤ v) : 0 ≤ dot x a := by
  induction x generalizing a with
  | nil => simp [dot]
  | cons x xs ih =>
    cases a with
    | nil => simp [dot]
    | cons a as =>
      apply Int.add_nonneg (Int.mul_nonneg (hx x (by simp)) (ha a (by simp)))
      exact ih _ (fun v hv => hx _ (by simp [hv])) (fun v hv => ha _ (by simp [hv]))

private theorem dot_ge_one (x a : List Int) (i : Nat)
    (hx : ∀ v ∈ x, 0 ≤ v) (ha : ∀ v ∈ a, 0 ≤ v)
    (xi : x[i]? = some 1) (ai : a[i]? = some 1) : 1 ≤ dot x a := by
  induction x generalizing a i with
  | nil => simp at xi
  | cons x xs ih =>
    cases a with
    | nil => simp at ai
    | cons a as =>
      have hx' : ∀ v ∈ xs, 0 ≤ v := fun v hv => hx _ (by simp [hv])
      have ha' : ∀ v ∈ as, 0 ≤ v := fun v hv => ha _ (by simp [hv])
      cases i with
      | zero =>
        simp at xi ai
        have := dot_nonneg xs as hx' ha'
        simp [dot, xi, ai]; omega
      | succ i =>
        have hp := Int.mul_nonneg (hx x (by simp)) (ha a (by simp))
        have ht := ih as i hx' ha' (by simpa using xi) (by simpa using ai)
        simp only [dot]; omega

private theorem atD_bounds (x : List Int) (i : Nat) (hx : ∀ v ∈ x, 0 ≤ v ∧ v ≤ 1) :
    0 ≤ atD x i ∧ atD x i ≤ 1 := by
  cases h : x[i]? with
  | none => simp [atD, h]
  | some z =>
    simpa [atD, h] using hx z (List.mem_of_getElem? h)

private theorem dot_neg_ones (x : List Int) :
    dot x (List.replicate x.length (-1)) = -x.sum := by
  induction x with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, dot, ih, Int.mul_neg, Int.neg_add]

/-- Every set hitting all 35 four-vertex constraints contains at least twelve of
the numbered triples. The vector consists of integer indicators in [0,1]. -/
theorem twelve_le (x : List Int) (length_x : x.length = 35)
    (box : ∀ v ∈ x, 0 ≤ v ∧ v ≤ 1)
    (hit : ∀ q ∈ clauses, ∃ i ∈ q, i < 35 ∧ x[i]? = some 1) : 12 ≤ x.sum := by
  apply Classical.byContradiction
  intro h
  apply no_eleven x
  intro r hr
  simp only [rows, List.mem_append, List.mem_map, List.mem_singleton] at hr
  rcases hr with ((⟨q,hq,rfl⟩ | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩) | rfl
  · obtain ⟨i,hi,hlt,hx⟩ := hit _ hq
    have ha : ∀ v ∈ (clauseRow q).coefficients, 0 ≤ v := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      split <;> decide
    have ai : (clauseRow q).coefficients[i]? = some 1 := by
      simp [clauseRow, hlt, hi]
    have hh := dot_ge_one x _ i (fun v hv => (box v hv).1) ha hx ai
    change 0 ≤ -1 + dot x (clauseRow q).coefficients
    omega
  · have hh := (atD_bounds x i box).1
    simpa [Row.eval, lowerRow, dot_entry] using hh
  · have hh := (atD_bounds x i box).2
    simp [Row.eval, upperRow, dot_entry, Int.mul_neg]
    omega
  · have hh := dot_neg_ones x
    rw [length_x] at hh
    change 0 ≤ 11 + dot x (List.replicate 35 (-1))
    omega

#print axioms twelve_le
end FleetHelpers.SevenCertificate
