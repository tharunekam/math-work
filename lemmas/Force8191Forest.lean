import Init

namespace Force8191Forest

def total (f : Nat → Nat) (xs : List Nat) : Nat := (xs.map f).sum

private theorem total_mono {f g : Nat → Nat} (xs : List Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem total_perm {xs ys : List Nat} (f : Nat → Nat) (hp : xs.Perm ys) :
    total f xs = total f ys := by
  induction hp with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a + ·) ih
  | swap x y zs => simp [total, Nat.add_left_comm]
  | trans _ _ hh hk => exact hh.trans hk

theorem total_subset {xs ys : List Nat} (f : Nat → Nat) (hx : xs.Nodup)
    (hin : ∀ x ∈ xs, x ∈ ys) : total f xs ≤ total f ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hx
    have ay := hin a (List.mem_cons_self ..)
    have hsub : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x h
      exact (List.mem_erase_of_ne (show x ≠ a by intro heq; subst x; exact ha h)).mpr (hin x (List.mem_cons_of_mem _ h))
    rw [total_perm f (List.perm_cons_erase ay)]
    exact Nat.add_le_add_left (ih hn hsub) _

private theorem total_split (cost budget : Nat → Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, cost x ≤ budget x) :
    total cost xs + total (fun x => budget x-cost x) xs = total budget xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hhead := h a (List.mem_cons_self ..)
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change (cost a + total cost xs) + ((budget a-cost a) + total (fun x => budget x-cost x) xs) = budget a + total budget xs
    omega

/-- Charge each nonbase budget to an eligible child. Distinct charged children
ensure that their spare budgets can be spent only once. -/
theorem charge (roots rest : List Nat) (child cost budget : Nat → Nat)
    (hcost : ∀ x ∈ roots ++ rest, cost x ≤ budget x)
    (hmem : ∀ p ∈ rest, child p ∈ roots ++ rest)
    (hdist : (rest.map child).Nodup)
    (hedge : ∀ p ∈ rest, budget p + cost (child p) ≤ budget (child p)) :
    total cost (roots ++ rest) ≤ total budget roots := by
  let spare := fun q => budget q - cost q
  have localBound : total budget rest ≤ total spare (rest.map child) := by
    have h := total_mono (f := budget) (g := fun p => spare (child p)) rest
      (fun p hp => by have := hedge p hp; dsimp [spare]; omega)
    simpa only [total, List.map_map, Function.comp_def] using h
  have dominates := total_subset spare hdist (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact hmem p hp)
  have used := Nat.le_trans localBound dominates
  have split := total_split cost budget (roots++rest) hcost
  change total cost (roots++rest) + total spare (roots++rest) = _ at split
  rw [show total budget (roots++rest) = total budget roots + total budget rest by
    simp [total]] at split
  omega

/-- Only the larger candidate-base list must be enumerated explicitly. -/
theorem candidate_bound (seeds rest candidates : List Nat) (child cost budget : Nat → Nat)
    (hs : seeds.Nodup) (hseeds : ∀ q ∈ seeds, q ∈ candidates)
    (hcost : ∀ x ∈ seeds ++ rest, cost x ≤ budget x)
    (hmem : ∀ p ∈ rest, child p ∈ seeds ++ rest) (hdist : (rest.map child).Nodup)
    (hedge : ∀ p ∈ rest, budget p + cost (child p) ≤ budget (child p)) :
    total cost (seeds ++ rest) ≤ total budget candidates :=
  Nat.le_trans (charge seeds rest child cost budget hcost hmem hdist hedge)
    (total_subset budget hs hseeds)

/-- Budget measured in thirds of the scaled reciprocal. -/
def seedBudget (discount : Nat → Bool) (w : Nat → Nat) (q : Nat) : Nat :=
  if discount q then 4*w q else 6*w q

private theorem ratio {p q k S : Nat} {w : Nat → Nat} (hq : 1 < q)
    (hpw : (p-1)*w p = S) (hqw : (q-1)*w q = S)
    (hstep : k*(q-1) ≤ p-1) : k*w p ≤ w q := by
  apply Nat.le_of_mul_le_mul_left (c := q-1) _ (by omega)
  calc
    (q-1)*(k*w p) = (k*(q-1))*w p := by ac_rfl
    _ ≤ (p-1)*w p := Nat.mul_le_mul_right _ hstep
    _ = (q-1)*w q := hpw.trans hqw.symm

/-- For a common positive-denominator scale S, an ordinary child q pays for
an edge starting at p ≥ 2q−1. A discounted child only needs 4/3 of its own
cost when p−1 ≥ 6(q−1). -/
theorem reciprocal_charge (roots rest : List Nat) (child w : Nat → Nat)
    (discount : Nat → Bool) (S : Nat)
    (hw : ∀ p ∈ roots ++ rest, (p-1)*w p = S)
    (hq : ∀ p ∈ rest, 1 < child p)
    (hmem : ∀ p ∈ rest, child p ∈ roots ++ rest)
    (hdist : (rest.map child).Nodup)
    (hstep : ∀ p ∈ rest, 2*(child p-1) ≤ p-1)
    (hstrong : ∀ p ∈ rest, discount (child p) = true → 6*(child p-1) ≤ p-1) :
    total (fun p => 3*w p) (roots ++ rest) ≤ total (seedBudget discount w) roots := by
  apply charge roots rest child
  · intro p hp
    unfold seedBudget
    split <;> omega
  · exact hmem
  · exact hdist
  · intro p hp
    have wp := hw p (List.mem_append_right _ hp)
    have wq := hw (child p) (hmem p hp)
    have cap : seedBudget discount w p ≤ 6*w p := by
      unfold seedBudget
      split <;> omega
    unfold seedBudget
    by_cases hh : discount (child p) = true
    · rw [if_pos hh]
      have bound := ratio (hq p hp) wp wq (hstrong p hp hh)
      unfold seedBudget at cap
      omega
    · rw [if_neg hh]
      have bound := ratio (hq p hp) wp wq (hstep p hp)
      unfold seedBudget at cap
      omega

end Force8191Forest
