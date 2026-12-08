import Alternative41Forest
import Alternative41RefinedBudget
import Force8191Euler

namespace Alternative41Refinement

open Force8191ForestSupport Force8191Euler

theorem residual_bound (xs : List Nat) {L : Nat} (hL : 0<L) (cost : Nat → Nat)
    (cover : ∀ p ∈ xs, L ≤ p*cost p)
    (small : 100000000*mass cost xs ≤ 1728*L) :
    99998272*eulerNum xs ≤ 100000000*xs.prod := by
  have b := product_bound xs L cost cover
  have le : 99998272*L ≤ 100000000*(L-mass cost xs) := by omega
  apply Nat.le_of_mul_le_mul_left (c:=L) _ hL
  calc
    _ = (99998272*L)*eulerNum xs := by ac_rfl
    _ ≤ (100000000*(L-mass cost xs))*eulerNum xs := Nat.mul_le_mul_right _ le
    _ ≤ 100000000*(L*xs.prod) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

def fixed : List Nat := [3,5,7,13,127,163,1303,3301,3361,8191,26407]

private theorem prefactor {u v : Nat} (hu : 2^64 ≤ u) (hv : 2^64 ≤ v) :
    100000000*(u+1)*(v+1)*eulerNum fixed < 99998272*(2*u*v)*fixed.prod := by
  let U := 2^64
  let V := 2^64
  have bu : (u+1)*U ≤ (U+1)*u := by rw [Nat.add_one_mul,Nat.add_one_mul,Nat.mul_comm u]; omega
  have bv : (v+1)*V ≤ (V+1)*v := by rw [Nat.add_one_mul,Nat.add_one_mul,Nat.mul_comm v]; omega
  have num : 100000000*(U+1)*(V+1)*eulerNum fixed < 99998272*(2*U*V)*fixed.prod := by decide +kernel
  have pu : 0<u := by omega
  have pv : 0<v := by omega
  apply Nat.lt_of_mul_lt_mul_right (a:=U*V)
  calc
    _ = (100000000*eulerNum fixed)*(((u+1)*U)*((v+1)*V)) := by ac_rfl
    _ ≤ (100000000*eulerNum fixed)*(((U+1)*u)*((V+1)*v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul bu bv)
    _ = (100000000*(U+1)*(V+1)*eulerNum fixed)*(u*v) := by ac_rfl
    _ < (99998272*(2*U*V)*fixed.prod)*(u*v) := Nat.mul_lt_mul_of_pos_right num (Nat.mul_pos pu pv)
    _ = _ := by ac_rfl

/-- The exact unitary-perfect product contradicts the residual bound. -/
theorem impossible {u v : Nat} (hu : 2^64 ≤ u) (hv : 2^64 ≤ v)
    (xs : List Nat) (positive : 0 < xs.prod)
    (cap : 99998272 * eulerNum xs ≤ 100000000*xs.prod)
    (balance : (u+1)*(v+1)*eulerNum fixed*eulerNum xs = 2*u*v*fixed.prod*xs.prod) : False := by
  have total := Nat.mul_lt_mul_of_pos_right (prefactor hu hv) positive
  have contradiction : 99998272*(2*u*v*fixed.prod*xs.prod) < 99998272*(2*u*v*fixed.prod*xs.prod) := by
    calc
      _ = ((u+1)*(v+1)*eulerNum fixed)*(99998272*eulerNum xs) := by rw [← balance]; ac_rfl
      _ ≤ ((u+1)*(v+1)*eulerNum fixed)*(100000000*xs.prod) := Nat.mul_le_mul_left _ cap
      _ = (100000000*(u+1)*(v+1)*eulerNum fixed)*xs.prod := by ac_rfl
      _ < (99998272*(2*u*v)*fixed.prod)*xs.prod := total
      _ = _ := by ac_rfl
  exact Nat.lt_irrefl _ contradiction


private theorem positive_product (xs : List Nat) (h : ∀ p ∈ xs, 0<p) : 0 < xs.prod := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    exact Nat.mul_pos (h p (List.mem_cons_self ..))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem product_le_euler (xs : List Nat) : xs.prod ≤ eulerNum xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p ps ih => exact Nat.mul_le_mul (Nat.le_succ _) ih

private theorem product_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (a * ·) ih
  | swap a b rest => simp [Nat.mul_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂


private theorem excess_member {u v : Nat} (hu : 0<u) (hv : 0<v) (xs : List Nat)
    (large : ∀ p ∈ xs, 0<p)
    (balance : (u+1)*(v+1)*eulerNum fixed*eulerNum xs = 2*u*v*fixed.prod*xs.prod)
    {p : Nat} (hp : p ∈ xs) (excess : 2*fixed.prod*p < eulerNum fixed*(p+1)) : False := by
  let rest := xs.erase p
  have perm : xs.Perm (p::rest) := List.perm_cons_erase hp
  have ep : eulerNum xs = eulerNum (p::rest) := product_perm (perm.map _)
  have pp := product_perm perm
  rw [ep,pp] at balance
  change (u+1)*(v+1)*eulerNum fixed*((p+1)*eulerNum rest) = 2*u*v*fixed.prod*(p*rest.prod) at balance
  have pos := positive_product rest (fun q hq => large q (List.erase_subset hq))
  have uv : u*v ≤ (u+1)*(v+1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have contr : 2*u*v*fixed.prod*(p*rest.prod) < (u+1)*(v+1)*eulerNum fixed*((p+1)*eulerNum rest) := calc
    _ = (2*fixed.prod*p)*(u*v*rest.prod) := by ac_rfl
    _ < (eulerNum fixed*(p+1))*(u*v*rest.prod) :=
      Nat.mul_lt_mul_of_pos_right excess (Nat.mul_pos (Nat.mul_pos hu hv) pos)
    _ ≤ (eulerNum fixed*(p+1))*(((u+1)*(v+1))*eulerNum rest) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul uv (product_le_euler rest))
    _ = _ := by ac_rfl
  omega

/-- Once 26407 is present, 131071 is forced among the remaining primes. The
leaf groups use subset products of 1303, 3361, 8191 and 26407. A common
nonempty product forces a common ordinary supplier of any two such leaves. -/
theorem forces_131071 {u v : Nat} (hu : 2^64≤u) (hv : 2^64≤v) (V : List Nat)
    (nd : V.Nodup) (outside : 26407 ∉ V) (large : ∀ p ∈ V, 18128<p)
    (prime : ∀ p ∈ V, ∀ d, 1<d → d<p → p%d≠0)
    (ban : ∀ p ∈ V, ∀ z ∈ Alternative41Forest.occupied, ¬ z ∣ p+1)
    (unique : ∀ q ∈ V, ∀ p ∈ V, ∀ r ∈ V, q ∣ p+1 → q ∣ r+1 → p=r)
    (group : Nat → Nat)
    (rep : ∀ p ∈ leaves V, group p < 16 ∧ ∃ b c : Nat, 1≤b ∧
      p+1=2^b*41^c*Alternative41RefinedSeeds.anchor (group p))
    (group_unique : ∀ p ∈ leaves V, ∀ q ∈ leaves V, group p≠0 → group p=group q → p=q)
    (balance : (u+1)*(v+1)*eulerNum fixed*eulerNum V=2*u*v*fixed.prod*V.prod) : 131071 ∈ V := by
  apply Classical.byContradiction
  intro missing
  have positive (p : Nat) (hp : p ∈ V) : 0<p := by have h := large p hp; omega
  have over {p : Nat} (h : 2*fixed.prod*p < eulerNum fixed*(p+1)) : p ∉ V :=
    fun hp => excess_member (by omega) (by omega) V positive balance hp h
  have available (p : Nat) (hp : p∈leaves V) : p ∉ Alternative41RefinedSeeds.banned := by
    intro hb
    have hV := (mem_leaves.mp hp).1
    simp only [Alternative41RefinedSeeds.banned,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact outside hV
    · exact over (by decide +kernel) hV
    · exact over (by decide +kernel) hV
    · exact over (by decide +kernel) hV
    · exact missing hV
  let L := denominator V
  let w := fun p => L/(p-1)
  have forest := Alternative41Forest.charge_bound V nd (fun p hp => by have h := large p hp; omega)
    prime ban unique
  have grid := Alternative41RefinedBudget.budget_bound (leaves V) group L (leaves_nodup nd)
    rep group_unique (fun p hp => large p (mem_leaves.mp hp).1) available
    (fun p hp => prime p (mem_leaves.mp hp).1)
  have small : 100000000*mass w V ≤ 1728*L := by
    change 32*mass w V ≤ ((leaves V).map (fun p => Alternative41Seeds.coeff p*w p)).sum at forest
    change 10^12*((leaves V).map (fun p => Alternative41Seeds.coeff p*w p)).sum ≤ 552589772*L at grid
    omega
  have cap := residual_bound V (denominator_pos V (fun p hp => by have h := large p hp; omega)) w
    (fun p hp => Nat.le_trans (Nat.le_of_eq (denominator_exact V hp).symm)
      (Nat.mul_le_mul_right _ (Nat.sub_le ..))) small
  exact impossible hu hv V (positive_product V positive) cap balance

end Alternative41Refinement
