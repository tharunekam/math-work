import Init

namespace E138Regularity.Higher

private theorem sum_map_le {X : Type} (xs : List X) (f g : X → Nat)
    (le : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (le x (by simp)) (ih (fun y hy => le y (by simp [hy])))

private theorem sum_bounded {X : Type} (xs : List X) (f : X → Nat) (a : Nat)
    (cap : ∀ x ∈ xs, f x ≤ a) : (xs.map f).sum ≤ xs.length*a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change f x + (xs.map f).sum ≤ (xs.length+1)*a
    rw [Nat.add_mul,Nat.one_mul]
    have h := cap x (by simp)
    have tail := ih (fun y hy => cap y (by simp [hy]))
    omega

private theorem marked_sum {X : Type} [DecidableEq X] (xs : List X) (q : X) (m b : Nat) :
    (xs.map (fun x => (if x=q then m else 0)+b)).sum = xs.count q*m + xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x=q
    · subst x
      simp only [List.map_cons,List.sum_cons,List.count_cons_self,List.length_cons,
        if_true,ih,Nat.add_mul,Nat.one_mul]
      omega
    · simp only [List.map_cons,List.sum_cons,List.length_cons,if_neg h,Nat.zero_add,ih]
      rw [List.count_cons_of_ne h,Nat.add_mul,Nat.one_mul]
      omega

/-- Among p⁴ rectangles there are at most 4p³ with a repeated edge
shift. When the two column coordinates differ, each fixed remaining
coordinate has at most three bad partners: itself and the two translates
that would force opposite edges to agree. -/
theorem at_most_four_collision_slices {X : Type} [DecidableEq X]
    (xs : List X) (unique : xs.Nodup) (bad : X → X → X → X → Bool)
    (plus minus : X → X → X → X)
    (collides : ∀ y y' x x', bad y y' x x'=true →
      y=y' ∨ x' ∈ [x,plus y y' x,minus y y' x]) :
    (xs.map (fun y => (xs.map (fun y' => (xs.map (fun x =>
      (xs.filter (bad y y' x)).length)).sum)).sum)).sum ≤ 4*xs.length^3 := by
  let p := xs.length
  let counts (y y' x : X) := (xs.filter (bad y y' x)).length
  let pairCount (y y' : X) := (xs.map (counts y y')).sum
  have three (y y' x : X) (neq : y ≠ y') : counts y y' x ≤ 3 := by
    let chosen := xs.filter (bad y y' x)
    have sub : chosen ⊆ [x,plus y y' x,minus y y' x] := by
      intro v hv
      exact (collides y y' x v (List.mem_filter.mp hv).2).resolve_left neq
    exact List.Nodup.length_le_of_subset (unique.filter _) sub
  have row (y y' : X) : pairCount y y' ≤ (if y'=y then p*p else 0)+3*p := by
    by_cases eq : y'=y
    · have cap := sum_bounded xs (counts y y') p (fun x _ => List.length_filter_le _ _)
      simp only [if_pos eq]
      exact Nat.le_trans cap (Nat.le_add_right _ _)
    · have cap := sum_bounded xs (counts y y') 3 (fun x _ => three y y' x (Ne.symm eq))
      simpa only [if_neg eq,Nat.zero_add,Nat.mul_comm,p] using cap
  have outer (y : X) : (xs.map (pairCount y)).sum ≤ 4*(p*p) := by
    have step := sum_map_le xs (pairCount y) _ (fun y' _ => row y y')
    rw [marked_sum] at step
    have hits : xs.count y ≤ 1 := (List.nodup_iff_count.mp unique) y
    have diag := Nat.mul_le_mul_right (p*p) hits
    rw [Nat.one_mul] at diag
    change _ ≤ xs.count y*(p*p) + p*(3*p) at step
    rw [← Nat.mul_assoc p 3 p,Nat.mul_comm p 3,Nat.mul_assoc 3 p p] at step
    omega
  have total := sum_bounded xs (fun y => (xs.map (pairCount y)).sum) (4*(p*p))
    (fun y _ => outer y)
  calc
    _ ≤ p*(4*(p*p)) := total
    _ = 4*xs.length^3 := by
      change p*(4*(p*p))=4*p^3
      rw [← Nat.mul_assoc p 4 (p*p),Nat.mul_comm p 4,Nat.mul_assoc 4 p (p*p)]
      rw [Nat.pow_succ p 2,Nat.pow_succ p 1,Nat.pow_one,Nat.mul_assoc]

end E138Regularity.Higher
