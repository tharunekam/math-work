import Alternative41Forest
import Alternative41BaseBudget
import Force8191Euler

namespace Alternative41Disjunction

open Force8191ForestSupport Force8191Euler

theorem residual_bound (xs : List Nat) {L : Nat} (hL : 0<L) (cost : Nat → Nat)
    (cover : ∀ p ∈ xs, L ≤ p*cost p)
    (small : 1000000*mass cost xs ≤ 55*L) :
    999945*eulerNum xs ≤ 1000000*xs.prod := by
  have b := product_bound xs L cost cover
  have le : 999945*L ≤ 1000000*(L-mass cost xs) := by omega
  apply Nat.le_of_mul_le_mul_left (c:=L) _ hL
  calc
    _ = (999945*L)*eulerNum xs := by ac_rfl
    _ ≤ (1000000*(L-mass cost xs))*eulerNum xs := Nat.mul_le_mul_right _ le
    _ ≤ 1000000*(L*xs.prod) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

def fixed : List Nat := [3,5,7,13,127,163,1303,3301,3361,8191]

private theorem prefactor {u v : Nat} (hu : 2^64 ≤ u) (hv : 2^64 ≤ v) :
    1000000*(u+1)*(v+1)*eulerNum fixed < 999945*(2*u*v)*fixed.prod := by
  let U := 2^64
  let V := 2^64
  have bu : (u+1)*U ≤ (U+1)*u := by rw [Nat.add_one_mul,Nat.add_one_mul,Nat.mul_comm u]; omega
  have bv : (v+1)*V ≤ (V+1)*v := by rw [Nat.add_one_mul,Nat.add_one_mul,Nat.mul_comm v]; omega
  have num : 1000000*(U+1)*(V+1)*eulerNum fixed < 999945*(2*U*V)*fixed.prod := by decide +kernel
  have pu : 0<u := by omega
  have pv : 0<v := by omega
  apply Nat.lt_of_mul_lt_mul_right (a:=U*V)
  calc
    _ = (1000000*eulerNum fixed)*(((u+1)*U)*((v+1)*V)) := by ac_rfl
    _ ≤ (1000000*eulerNum fixed)*(((U+1)*u)*((V+1)*v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul bu bv)
    _ = (1000000*(U+1)*(V+1)*eulerNum fixed)*(u*v) := by ac_rfl
    _ < (999945*(2*U*V)*fixed.prod)*(u*v) := Nat.mul_lt_mul_of_pos_right num (Nat.mul_pos pu pv)
    _ = _ := by ac_rfl

/-- The exact unitary-perfect product contradicts the residual bound. -/
theorem impossible {u v : Nat} (hu : 2^64 ≤ u) (hv : 2^64 ≤ v)
    (xs : List Nat) (positive : 0 < xs.prod)
    (cap : 999945 * eulerNum xs ≤ 1000000*xs.prod)
    (balance : (u+1)*(v+1)*eulerNum fixed*eulerNum xs = 2*u*v*fixed.prod*xs.prod) : False := by
  have total := Nat.mul_lt_mul_of_pos_right (prefactor hu hv) positive
  have contradiction : 999945*(2*u*v*fixed.prod*xs.prod) < 999945*(2*u*v*fixed.prod*xs.prod) := by
    calc
      _ = ((u+1)*(v+1)*eulerNum fixed)*(999945*eulerNum xs) := by rw [← balance]; ac_rfl
      _ ≤ ((u+1)*(v+1)*eulerNum fixed)*(1000000*xs.prod) := Nat.mul_le_mul_left _ cap
      _ = (1000000*(u+1)*(v+1)*eulerNum fixed)*xs.prod := by ac_rfl
      _ < (999945*(2*u*v)*fixed.prod)*xs.prod := total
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

/-- The two alternative ordinary primes together already give excess Euler abundance. -/
theorem not_both {u v : Nat} (hu : 0<u) (hv : 0<v) (V : List Nat)
    (large : ∀ p ∈ V, 0<p)
    (balance : (u+1)*(v+1)*eulerNum fixed*eulerNum V = 2*u*v*fixed.prod*V.prod)
    (left : 26407 ∈ V) (right : 53791 ∈ V) : False := by
  let xs := (V.erase 26407).erase 53791
  have hr : 53791 ∈ V.erase 26407 := (List.mem_erase_of_ne (by decide)).mpr right
  have perm : V.Perm (26407::53791::xs) :=
    (List.perm_cons_erase left).trans (List.Perm.cons _ (List.perm_cons_erase hr))
  have ep : eulerNum V = eulerNum (26407::53791::xs) := product_perm (perm.map _)
  have pp := product_perm perm
  rw [ep,pp] at balance
  change (u+1)*(v+1)*eulerNum fixed*(26408*(53792*eulerNum xs)) =
    2*u*v*fixed.prod*(26407*(53791*xs.prod)) at balance
  have hx : 0<xs.prod := positive_product xs
    (fun p hp => large p (List.erase_subset (List.erase_subset hp)))
  have core_gap : 2*fixed.prod*(26407*53791) < eulerNum fixed*(26408*53792) := by decide +kernel
  have uv : u*v ≤ (u+1)*(v+1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have impossible_lt : 2*u*v*fixed.prod*(26407*(53791*xs.prod)) <
      (u+1)*(v+1)*eulerNum fixed*(26408*(53792*eulerNum xs)) := calc
    _ = (2*fixed.prod*(26407*53791))*(u*v*xs.prod) := by ac_rfl
    _ < (eulerNum fixed*(26408*53792))*(u*v*xs.prod) :=
      Nat.mul_lt_mul_of_pos_right core_gap (Nat.mul_pos (Nat.mul_pos hu hv) hx)
    _ ≤ (eulerNum fixed*(26408*53792))*(((u+1)*(v+1))*eulerNum xs) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul uv (product_le_euler xs))
    _ = _ := by ac_rfl
  omega

/-- Exactly one of 26407 and 53791 occurs in an ordinary support outside the
ten forced primes. Inputs are the actual special Euler factors, the finite
support, its ordinary supplier laws, and its full leaf factorization. -/
theorem exclusive_alternative {u v : Nat} (hu : 2^64≤u) (hv : 2^64≤v)
    (V : List Nat) (nd : V.Nodup) (large : ∀ p ∈ V, 18128<p)
    (prime : ∀ p ∈ V, ∀ d, 1<d → d<p → p%d≠0)
    (ban : ∀ p ∈ V, ∀ z ∈ Alternative41Forest.occupied, ¬z ∣ p+1)
    (unique : ∀ q ∈ V, ∀ p ∈ V, ∀ r ∈ V, q ∣ p+1 → q ∣ r+1 → p=r)
    (represent : ∀ p ∈ V, (∀ q ∈ V, ¬q ∣ p+1) →
      ∃ j b c : Nat, j<16 ∧ 1≤b ∧ p+1=2^b*41^c*Alternative41Seeds.anchorProduct j)
    (balance : (u+1)*(v+1)*eulerNum fixed*eulerNum V=2*u*v*fixed.prod*V.prod) :
    (26407 ∈ V ∨ 53791 ∈ V) ∧ ¬(26407 ∈ V ∧ 53791 ∈ V) := by
  have positive (p : Nat) (hp : p ∈ V) : 0 < p := by have := large p hp; omega
  constructor
  · by_cases hl : 26407 ∈ V
    · exact Or.inl hl
    · by_cases hr : 53791 ∈ V
      · exact Or.inr hr
      · let L := denominator V
        let w := fun p => L/(p-1)
        have forest := Alternative41Forest.charge_bound V nd (fun p hp => by have := large p hp; omega)
          prime ban unique
        have grid := Alternative41BaseBudget.budget_bound (leaves V) L (leaves_nodup nd)
          (fun p hp => represent p (mem_leaves.mp hp).1 (mem_leaves.mp hp).2)
          (fun p hp => large _ (mem_leaves.mp hp).1)
          ⟨fun hp => hl (mem_leaves.mp hp).1, fun hp => hr (mem_leaves.mp hp).1⟩
          (fun p hp => prime _ (mem_leaves.mp hp).1)
        have massBound : 1000000*mass w V ≤ 55*L := by
          change 32*mass w V ≤ ((leaves V).map (fun p => Alternative41Seeds.coeff p*w p)).sum at forest
          change 1000000000000*((leaves V).map (fun p => Alternative41Seeds.coeff p*w p)).sum ≤ 1753600000*L at grid
          omega
        have cap := residual_bound V (denominator_pos V (fun p hp => by have := large p hp; omega)) w
          (fun p hp => Nat.le_trans (Nat.le_of_eq (denominator_exact V hp).symm)
            (Nat.mul_le_mul_right _ (Nat.sub_le ..))) massBound
        exact False.elim (impossible hu hv V (positive_product V positive) cap balance)
  · exact fun h => not_both (by omega) (by omega) V positive balance h.1 h.2

end Alternative41Disjunction
