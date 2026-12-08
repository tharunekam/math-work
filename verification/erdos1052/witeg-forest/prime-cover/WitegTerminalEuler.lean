prelude
import WitegRefinedTagMass
import WitegBudgetSmall
import Init.Data.List.Erase
import Init.Data.List.Pairwise
import Init.Data.Rat.Lemmas
import Init.Data.List.Perm
import Init.Data.AC
import Init.Omega

namespace WitegTerminalEuler
open WitegTagCancellation WitegRefinedPrices
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩

def cost (p : Nat) : Rat := 2/((p+1:Nat):Rat)
def mass : List Nat → Rat
  | [] => 0
  | p::ps => cost p + mass ps

private theorem cost_pos (p : Nat) : 0<cost p := by
  rw [cost,Rat.div_def]
  exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))

private theorem cap_one {p : Nat} (hp : 1<p) : 1≤cap p := by
  have v : 0<((p-1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_of_mul_le_mul_right (c:=((p-1:Nat):Rat)) _ v
  rw [Rat.one_mul,cap,Rat.div_mul_cancel (Rat.ne_of_gt v)]
  exact Rat.natCast_le_natCast.mpr (by omega)

private theorem cap_identity {p : Nat} (hp : 1<p) : cap p*(1-cost p)=1 := by
  let x : Rat := ((p+1:Nat):Rat)
  let y : Rat := ((p-1:Nat):Rat)
  have xn : x≠0 := fun h => by have := Rat.natCast_eq_zero_iff.mp h; omega
  have yn : y≠0 := fun h => by have := Rat.natCast_eq_zero_iff.mp h; omega
  have eq : y+2=x := (Rat.natCast_add (p-1) 2).symm.trans (congrArg (fun n : Nat => (n:Rat)) (by omega : p-1+2=p+1))
  have diff : x-2=y := by rw [←eq, Rat.add_sub_cancel]
  have back : (1-2/x)*x=y := by
    rw [Rat.sub_eq_add_neg,Rat.add_mul,Rat.one_mul,Rat.neg_mul,Rat.div_mul_cancel xn]
    simpa only [Rat.sub_eq_add_neg] using diff
  change (x/y)*(1-2/x)=1
  calc (x/y)*(1-2/x) = ((1-2/x)*x)*y⁻¹ := by rw [Rat.div_def x y]; ac_rfl
       _ = 1 := by rw [back,Rat.mul_inv_cancel y yn]

private theorem first_order_step {a b : Rat} (ha : 0≤a) (hb : 0≤b) :
    1-(a+b) ≤ (1-a)*(1-b) := by
  have expand : (1-a)*(1-b) = (1-(a+b))+a*b := by
    simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.mul_add,Rat.one_mul,Rat.mul_one,
      Rat.neg_mul,Rat.mul_neg,Rat.neg_neg,Rat.neg_add]
    ac_rfl
  rw [expand]
  have h : (1-(a+b))+0 ≤ (1-(a+b))+a*b := Rat.add_le_add_left.mpr (Rat.mul_nonneg ha hb)
  simpa only [Rat.add_zero] using h

private theorem mass_nonneg (xs : List Nat) : 0≤mass xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons p ps ih => exact Rat.add_nonneg (Rat.le_of_lt (cost_pos p)) ih

private theorem product_nonneg {xs : List Nat} (valid : ∀p∈xs, 1<p) : 0≤product cap xs := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
    exact Rat.mul_nonneg (Rat.le_trans (by decide : (0:Rat)≤1) (cap_one (valid p (by simp))))
      (ih (fun q hq => valid q (List.mem_cons_of_mem _ hq)))

private theorem first_order {xs : List Nat} (valid : ∀p∈xs, 1<p) :
    product cap xs*(1-mass xs) ≤ 1 := by
  induction xs with
  | nil => decide +kernel
  | cons p ps ih =>
    have vh := valid p (by simp)
    have vt (q) (hq : q∈ps) := valid q (List.mem_cons_of_mem _ hq)
    let c := cap p
    let v := product cap ps
    calc product cap (p::ps)*(1-mass (p::ps)) ≤ (c*v)*((1-cost p)*(1-mass ps)) :=
           Rat.mul_le_mul_of_nonneg_left (first_order_step (Rat.le_of_lt (cost_pos p)) (mass_nonneg ps)) (product_nonneg valid)
         _ = (cap p*(1-cost p))*(v*(1-mass ps)) := by dsimp [c]; ac_rfl
         _ ≤ 1 := by rw [cap_identity vh,Rat.one_mul]; exact ih vt

/-- The aggregate ceiling price for the omitted primes. -/
theorem omitted_product {xs : List Nat} {D : Rat} (valid : ∀p∈xs, 1<p)
    (covered : mass xs≤D) (small : D<1) : product cap xs ≤ 1/(1-D) := by
  have diff : 0<1-D := (Rat.lt_iff_sub_pos D 1).mp small
  apply Rat.le_of_mul_le_mul_right (c:=1-D) _ diff
  rw [Rat.div_mul_cancel (Rat.ne_of_gt diff)]
  have order : 1-D ≤ 1-mass xs := by
    simp only [Rat.sub_eq_add_neg]
    exact Rat.add_le_add_left.mpr (Rat.neg_le_neg covered)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left order (product_nonneg valid)) (first_order valid)

private theorem product_one_le {xs : List Nat} (valid : ∀ p∈xs, 1<p) : 1≤product cap xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons p ps ih =>
    have vt (q) (hq : q∈ps) := valid q (List.mem_cons_of_mem _ hq)
    have h := Rat.mul_le_mul_of_nonneg_right (cap_one (valid p (by simp))) (product_nonneg vt)
    rw [Rat.one_mul] at h
    exact Rat.le_trans (ih vt) h

private theorem prod_perm {xs ys : List Nat} (h : xs.Perm ys) : product cap xs = product cap ys := by
  induction h with
  | nil => rfl
  | cons p h ih => exact congrArg (fun a => cap p*a) ih
  | swap p q xs => simp only [product]; ac_rfl
  | trans h i hx hy => exact hx.trans hy

private theorem prod_append (xs ys : List Nat) : product cap (xs++ys) = product cap xs*product cap ys := by
  induction xs with
  | nil => exact (Rat.one_mul _).symm
  | cons p ps ih => simp only [List.cons_append,product,ih,Rat.mul_assoc]

/-- Set inclusion suffices on distinct actual primes; catalog order is arbitrary. -/
theorem known_product {actual catalog : List Nat} (distinct : actual.Nodup)
    (covered : ∀p∈actual, p∈catalog) (valid : ∀p∈catalog, 1<p) :
    product cap actual ≤ product cap catalog := by
  induction actual generalizing catalog with
  | nil => exact product_one_le valid
  | cons p ps ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have pm : p∈catalog := covered p (by simp)
    have tail_cov (q) (hq : q∈ps) : q∈catalog.erase p := by
      have ne : q≠p := fun e => fresh (e ▸ hq)
      exact (List.mem_erase_of_ne ne).mpr (covered q (List.mem_cons_of_mem _ hq))
    have ve (q) (hq : q∈catalog.erase p) := valid q (List.mem_of_mem_erase hq)
    rw [prod_perm (List.perm_cons_erase pm)]
    exact Rat.mul_le_mul_of_nonneg_left (ih nd tail_cov ve)
      (Rat.le_trans (by decide : (0:Rat)≤1) (cap_one (valid p pm)))

/-- Combine the catalog-covered prime factors with their omitted complement. -/
theorem terminal_bound (actual catalog : List Nat) (distinct : actual.Nodup)
    (va : ∀p∈actual, 1<p) (vc : ∀p∈catalog, 1<p) {D : Rat}
    (hidden_mass : mass (actual.filter (fun p => !catalog.contains p))≤D) (small : D<1) :
    product cap actual ≤ product cap catalog*(1/(1-D)) := by
  let known := actual.filter (fun p => catalog.contains p)
  let hidden := actual.filter (fun p => !catalog.contains p)
  have nd : known.Nodup := distinct.sublist List.filter_sublist
  have cov (p) (hp : p∈known) : p∈catalog := List.contains_iff_mem.mp (List.mem_filter.mp hp).2
  have vh (p) (hp : p∈hidden) := va p (List.mem_filter.mp hp).1
  have hk := known_product nd cov vc
  have ho := omitted_product vh hidden_mass small
  have all : product cap actual = product cap known*product cap hidden :=
    (prod_perm (List.filter_append_perm (fun p => catalog.contains p) actual)).symm.trans (prod_append known hidden)
  rw [all]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hk (product_nonneg vh))
    (Rat.mul_le_mul_of_nonneg_left ho (product_nonneg vc))

private theorem endpoints_eq (stripped : Nat → Nat) (pending : List Nat) (valid : ∀p∈pending, 2≤p) :
    product (fun p => if stripped p=1 then cap (max 2 p) else 1) pending =
    product cap (pending.filter (fun p => decide (stripped p=1))) := by
  induction pending with
  | nil => rfl
  | cons p ps ih =>
    have vt (q) (hq : q∈ps) := valid q (List.mem_cons_of_mem _ hq)
    by_cases h : stripped p=1
    · simp [product,h,Nat.max_eq_right (valid p (by simp)),ih vt]
    · simp [product,h,ih vt,Rat.one_mul]

/-- The stock upper branch's endpoint term is bounded by its exact known list
and stored corrected tail. Its sole analytic premise is the hidden mass estimate. -/
theorem endpoint_bound (stripped : Nat → Nat) (pending possible : List Nat)
    (w e : Nat) (mode : WitegForest.Mode) (ok : (WitegForest.makeConfig w e mode).valid=true)
    (distinct : pending.Nodup) (valid : ∀ p∈pending, 2≤p) (vc : ∀ p∈possible, 1<p)
    (hidden : mass ((pending.filter (fun p => decide (stripped p=1))).filter (fun p => !possible.contains p)) ≤
      WitegForest.BudgetGeometric.budget (WitegForest.ConfigBudget.kLimit (2^e))
        (WitegForest.ConfigBudget.iLimit w (2^e)) (1/(w:Rat)) (1/((2^e:Nat):Rat)) -
        WitegForest.BudgetGeometric.correctionValue (2^e) mode) :
    product (fun p => if stripped p=1 then cap (max 2 p) else 1) pending ≤
      product cap possible * WitegForest.Fraction.value (WitegForest.makeConfig w e mode).tailCap := by
  rw [endpoints_eq stripped pending valid,WitegForest.BudgetGeometric.tailCap_eq w e mode ok]
  have hv (p) (hp : p∈pending.filter (fun p => decide (stripped p=1))) : 1<p :=
    valid p (List.mem_filter.mp hp).1
  have bound := terminal_bound _ possible (distinct.sublist List.filter_sublist) hv vc hidden
    (WitegForest.BudgetGeometric.corrected_lt_one w e mode ok)
  simpa only [Rat.div_def, Rat.one_mul] using bound

#print axioms product_one_le
#print axioms prod_perm
#print axioms prod_append
#print axioms known_product
#print axioms terminal_bound
#print axioms endpoints_eq
#print axioms endpoint_bound
#print axioms cost_pos
#print axioms cap_one
#print axioms cap_identity
#print axioms first_order_step
#print axioms mass_nonneg
#print axioms product_nonneg
#print axioms first_order
#print axioms omitted_product
end WitegTerminalEuler
