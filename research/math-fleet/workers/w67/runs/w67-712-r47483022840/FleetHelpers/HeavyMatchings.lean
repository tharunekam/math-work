import Std

namespace FleetHelpers.HeavyMatchings

abbrev Pair := Nat × Nat

def endpoints (edges : List Pair) : List Nat := edges.flatMap fun e => [e.1,e.2]

/-- Sum the two-deletion bound over disjoint edges. The filter records the
members of a matching that also belong to the new vertex's link. -/
theorem sum_cuts (d : Nat → Nat) (link : Pair → Bool) (edges : List Pair) (cost : Nat)
    (cuts : ∀ p ∈ edges, cost + (if link p then 1 else 0) ≤ d p.1 + d p.2) :
    cost * edges.length + (edges.filter link).length ≤ ((endpoints edges).map d).sum := by
  induction edges with
  | nil => simp [endpoints]
  | cons e es ih =>
    have head := cuts e (by simp)
    have tail := ih (fun p hp => cuts p (by simp [hp]))
    cases h : link e <;>
      simp only [List.length_cons, Nat.mul_succ, List.filter_cons, h,
        Bool.false_eq_true, ↓reduceIte, List.length_cons,
        endpoints, List.flatMap_cons, List.cons_append, List.nil_append,
        List.map_cons, List.sum_cons] at head tail ⊢ <;> omega

private theorem weight_perm (d : Nat → Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    (xs.map d).sum = (ys.map d).sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Nine heavy pairs cover all eighteen vertices. Their deletion bounds
exhaust the entire sum of link degrees, so each matched link bit is zero. -/
theorem matched_absent (d : Nat → Nat) (link : Pair → Bool) (edges : List Pair)
    (size : edges.length = 9) (perfect : (endpoints edges).Perm (List.range 18))
    (total : ((List.range 18).map d).sum = 180)
    (cuts : ∀ p ∈ edges, 20 + (if link p then 1 else 0) ≤ d p.1 + d p.2) :
    ∀ p ∈ edges, link p = false := by
  have h := sum_cuts d link edges 20 cuts
  have eqSum : ((endpoints edges).map d).sum = ((List.range 18).map d).sum :=
    weight_perm d perfect
  rw [size,eqSum,total] at h
  have hz : (edges.filter link).length = 0 := by omega
  intro p hp
  cases hb : link p with
  | false => rfl
  | true =>
    have hm : p ∈ edges.filter link := List.mem_filter.mpr ⟨hp,hb⟩
    have pos := List.length_pos_of_mem hm
    omega

private theorem filter_mono (xs : List Pair) (p q : Pair → Bool)
    (sub : ∀ e ∈ xs, p e = true → q e = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => sub y (by simp [hy]))
    have hx := sub x (by simp)
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

/-- A set of valid heavy perfect matchings can leave fewer than ninety legal
positions for the ninety edges required in a link of a 576-edge extension. -/
theorem exclude_ninety (pairs : List Pair) (heavy link : Pair → Bool) (d : Nat → Nat)
    (matchings : List (List Pair))
    (witnesses : ∀ es ∈ matchings, es.length = 9 ∧ (endpoints es).Perm (List.range 18) ∧
      ∀ e ∈ es, heavy e = true)
    (count : (pairs.filter link).length = 90)
    (total : ((List.range 18).map d).sum = 180)
    (cuts : ∀ p, heavy p = true → 20 + (if link p then 1 else 0) ≤ d p.1 + d p.2)
    (remaining : (pairs.filter (fun e => decide (e ∉ matchings.flatten))).length < 90) : False := by
  have none : ∀ p ∈ matchings.flatten, link p = false := by
    intro p hp
    obtain ⟨es,hes,hp⟩ := List.mem_flatten.mp hp
    obtain ⟨sz,perm,hw⟩ := witnesses es hes
    exact matched_absent d link es sz perm total (fun e he => cuts e (hw e he)) p hp
  have subset := filter_mono pairs link (fun e => decide (e ∉ matchings.flatten)) (by
    intro e _ h
    apply decide_eq_true
    intro hm
    rw [none e hm] at h
    contradiction)
  omega

#print axioms matched_absent
#print axioms exclude_ninety

end FleetHelpers.HeavyMatchings
