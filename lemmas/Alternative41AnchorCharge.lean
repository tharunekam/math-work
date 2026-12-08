import Force8191Forest

namespace Alternative41AnchorCharge

open Force8191Forest

private theorem sum_mono (xs : List Nat) (f g : Nat → Nat)
    (h : ∀ p ∈ xs, f p ≤ g p) : total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    exact Nat.add_le_add (h p (List.mem_cons_self ..)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem map_nd (f : Nat → Nat) (xs : List Nat) (nd : xs.Nodup)
    (h : ∀ p ∈ xs, ∀ q ∈ xs, f p = f q → p=q) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons p xs ih =>
    obtain ⟨np, ht⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro hp
      obtain ⟨q,hq,he⟩ := List.mem_map.mp hp
      exact np ((h q (List.mem_cons_of_mem _ hq) p (List.mem_cons_self ..) he) ▸ hq)
    · exact ih ht (fun r hr s hs => h r (List.mem_cons_of_mem _ hr) s (List.mem_cons_of_mem _ hs))

private theorem split (xs : List Nat) (f : Nat → Nat) (keep : Nat → Bool) :
    total f xs = total f (xs.filter keep) + total f (xs.filter (fun p => !(keep p))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [total,h] at * <;> omega

/-- Separate anchor-free leaves from leaves with a selected nonempty anchor group.
The first list is bounded by its whole grid. Each group in the second list
contributes at most the individual cap on that group. -/
theorem group_bound (leaves freeGrid groups : List Nat) (group price cap : Nat → Nat)
    (nd : leaves.Nodup)
    (free : ∀ p ∈ leaves, group p=0 → p ∈ freeGrid)
    (indexed : ∀ p ∈ leaves, group p≠0 → group p ∈ groups)
    (small : ∀ p ∈ leaves, group p≠0 → price p ≤ cap (group p))
    (unique : ∀ p ∈ leaves, ∀ q ∈ leaves, group p≠0 → group p=group q → p=q) :
    total price leaves ≤ total price freeGrid + total cap groups := by
  let t := fun p => decide (group p=0)
  let lo := leaves.filter t
  let hi := leaves.filter (fun p => !(t p))
  have inLo {p : Nat} (hp : p ∈ lo) : p∈leaves ∧ group p=0 := by
    simpa [lo,t] using hp
  have inHi {p : Nat} (hp : p ∈ hi) : p∈leaves ∧ group p≠0 := by
    simpa [hi,t] using hp
  have nd0 : lo.Nodup := List.Pairwise.filter _ nd
  have nd1 : hi.Nodup := List.Pairwise.filter _ nd
  have low := total_subset price nd0 (fun p hp => free p (inLo hp).1 (inLo hp).2)
  have unused : (hi.map group).Nodup := map_nd group hi nd1
    (fun p hp q hq => unique p (inHi hp).1 q (inHi hq).1 (inHi hp).2)
  have hhi : total price hi ≤ total cap groups := calc
    _ ≤ total (fun p => cap (group p)) hi :=
      sum_mono _ _ _ (fun p hp => small p (inHi hp).1 (inHi hp).2)
    _ = total cap (hi.map group) := by simp [total,List.map_map,Function.comp_def]
    _ ≤ total cap groups := total_subset cap unused (by
      intro g hg
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
      exact indexed p (inHi hp).1 (inHi hp).2)
  exact Nat.le_trans (Nat.le_of_eq (split leaves price t)) (Nat.add_le_add low hhi)

/-- If a nonempty group specifies one ordinary divisor of every corresponding
leaf-plus-one, ordinary supplier uniqueness implies distinct leaves have
distinct groups. -/
theorem distinct_of_supplier (leaves : List Nat) (group pick : Nat → Nat)
    (divides : ∀ p ∈ leaves, group p≠0 → pick (group p) ∣ p+1)
    (unique : ∀ g, g≠0 → ∀ p ∈ leaves, ∀ q ∈ leaves,
      pick g ∣ p+1 → pick g ∣ q+1 → p=q) :
    ∀ p ∈ leaves, ∀ q ∈ leaves, group p≠0 → group p=group q → p=q := by
  intro p hp q hq positive eq
  apply unique (group p) positive p hp q hq (divides p hp positive)
  rw [eq]
  exact divides q hq (eq ▸ positive)

end Alternative41AnchorCharge
