import Init

namespace Erdos1052.Support53791.Catalogue

/-- Every candidate is classified only by explicit membership or a checked
proper divisor. The list of proposed witnesses need not be trusted. -/
def acceptedForm (primes divisors : List Nat) (n : Nat) : Bool :=
  let p := n - 1
  decide (p ≤ 18128) ||
    divisors.any (fun d => decide (1 < d ∧ d < p ∧ p % d = 0)) ||
    primes.contains p

def NoProperDivisor (p : Nat) : Prop :=
  ∀ d, 1 < d → d < p → ¬ d ∣ p

theorem candidate_of_form {ps ds : List Nat} {p : Nat}
    (large : 18128 < p) (prime : NoProperDivisor p)
    (ok : acceptedForm ps ds (p+1) = true) : p ∈ ps := by
  simp only [acceptedForm, Nat.add_sub_cancel, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.contains_iff_mem] at ok
  rcases ok with ((h | ⟨d, _, h, k, m⟩) | done)
  · omega
  · exact False.elim (prime d h k (Nat.dvd_of_mod_eq_zero m))
  · exact done

/-- Check all subsets of an increasing list of ordinary factors below a
multiplicative limit. When the least remaining factor is already too large,
only the empty subset can stay under the limit. -/
def allForms (ok : Nat → Bool) (cap : Nat) : Nat → List Nat → Bool
  | s, [] => ok s
  | s, q :: qs =>
    if s*q > cap then ok s
    else allForms ok cap s qs && allForms ok cap (s*q) qs

theorem product_pos {xs : List Nat} (h : ∀ q ∈ xs, 0 < q) : 0 < xs.prod := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    exact Nat.mul_pos (h x (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem sorted_sublist {ys xs : List Nat} (ysSort : ys.Pairwise (· < ·))
    (xsSort : xs.Pairwise (· < ·)) (incl : ys ⊆ xs) : ys.Sublist xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .slnil
    | cons y ys => exact False.elim (List.not_mem_nil (incl (by simp : y ∈ y::ys)))
  | cons x xs ih =>
    cases ys with
    | nil => exact List.nil_sublist _
    | cons y ys =>
      obtain ⟨xmin, xtail⟩ := List.pairwise_cons.mp xsSort
      obtain ⟨ymin, ytail⟩ := List.pairwise_cons.mp ysSort
      have ymem := List.mem_cons.mp (incl (by simp : y ∈ y::ys))
      rcases ymem with eq | ytailmem
      · subst y
        apply List.Sublist.cons_cons
        apply ih ytail xtail
        intro z hz
        have mem := List.mem_cons.mp (incl (List.mem_cons_of_mem x hz))
        exact mem.resolve_left (by have := ymin z hz; omega)
      · apply List.Sublist.cons
        apply ih (List.pairwise_cons.mpr ⟨ymin, ytail⟩) xtail
        intro z hz
        have mem := List.mem_cons.mp (incl hz)
        have xy := xmin y ytailmem
        apply mem.resolve_left
        rcases List.mem_cons.mp hz with rfl | h
        · omega
        · have := ymin z h
          omega

theorem allForms_sound {ok : Nat → Bool} {cap s : Nat} {xs parts : List Nat}
    (sorted : xs.Pairwise (· < ·)) (pos : ∀ x ∈ xs, 0 < x)
    (sub : parts.Sublist xs) (budget : s*parts.prod ≤ cap)
    (checked : allForms ok cap s xs = true) : ok (s*parts.prod) = true := by
  induction xs generalizing parts s with
  | nil =>
    cases sub
    simpa [allForms] using checked
  | cons x xs ih =>
    obtain ⟨xmin, ts⟩ := List.pairwise_cons.mp sorted
    have tp : ∀ x ∈ xs, 0 < x := fun y hy => pos y (by simp [hy])
    unfold allForms at checked
    split at checked
    next tooLarge =>
      cases parts with
      | nil => simpa using checked
      | cons q qs =>
        have qm := List.mem_cons.mp (sub.subset (by simp : q ∈ q::qs))
        have xq : x ≤ q := qm.elim (fun h => h ▸ Nat.le_refl _) (fun h => Nat.le_of_lt (xmin q h))
        have ppos := product_pos (xs:=qs) (fun z hz => pos z (sub.subset (by simp [hz])))
        have qle := Nat.le_mul_of_pos_right q ppos
        have bound := Nat.mul_le_mul_left s (Nat.le_trans xq qle)
        simp only [List.prod_cons] at budget
        omega
    next _ =>
      simp only [Bool.and_eq_true] at checked
      obtain ⟨skip, take⟩ := checked
      cases sub with
      | cons _ h => exact ih ts tp h budget skip
      | cons_cons _ h =>
        simp only [List.prod_cons, ← Nat.mul_assoc] at budget ⊢
        exact ih ts tp h budget take

end Erdos1052.Support53791.Catalogue
