module
prelude
public import RationalPowerOrder

@[expose] public section
namespace Erdos41.IndexedBH

/-- For proving a set of indexed values has order h it suffices to exclude equal
sums after all matching indices have been cancelled. -/
theorem cancel (h : Nat) (P : Nat → Prop) (f : Nat → Nat)
    (exclude : ∀ xs ys : List Nat, xs≠[] → xs.length≤h → xs.length=ys.length →
      (∀ a∈xs, P a) → (∀ b∈ys, P b) → (∀ a∈xs, a∉ys) →
      (xs.map f).sum=(ys.map f).sum → False)
    (k : Nat) (bound : k≤h) (xs ys : List Nat) (lx : xs.length≤k)
    (lengths : xs.length=ys.length) (px : ∀ a∈xs, P a) (py : ∀ b∈ys, P b)
    (sum : (xs.map f).sum=(ys.map f).sum) : xs.Perm ys := by
  induction k generalizing xs ys with
  | zero =>
    have ex : xs=[] := List.length_eq_zero_iff.mp (by omega)
    have ey : ys=[] := List.length_eq_zero_iff.mp (by omega)
    simp [ex,ey]
  | succ k ih =>
    by_cases empty : xs=[]
    · have ey : ys=[] := List.length_eq_zero_iff.mp (by simp [empty] at lengths; omega)
      simp [empty,ey]
    by_cases common : ∃ t, t∈xs ∧ t∈ys
    · obtain ⟨t,tx,ty⟩ := common
      have x := List.perm_cons_erase tx
      have y := List.perm_cons_erase ty
      have xlen := x.length_eq
      have ylen := y.length_eq
      simp only [List.length_cons] at xlen ylen
      have xsum := (x.map f).sum_nat
      have ysum := (y.map f).sum_nat
      simp only [List.map_cons,List.sum_cons] at xsum ysum
      have smaller := ih (by omega) (xs.erase t) (ys.erase t) (by omega) (by omega)
        (fun a ha => px a (List.mem_of_mem_erase ha)) (fun b hb => py b (List.mem_of_mem_erase hb))
        (by omega)
      exact x.trans ((smaller.cons t).trans y.symm)
    · exact False.elim (exclude xs ys empty (by omega) lengths px py
        (fun a ha hb => common ⟨a,ha,hb⟩) sum)

private theorem pull (P : Nat → Prop) (f : Nat → Nat) (xs : List Nat)
    (supported : ∀ x∈xs, ∃ i, P i ∧ f i=x) :
    ∃ ids : List Nat, (∀ i∈ids, P i) ∧ ids.map f=xs := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨i,hi,eq⟩ := supported x (by simp)
    obtain ⟨ids,h,hm⟩ := ih (fun y hy => supported y (List.mem_cons_of_mem x hy))
    refine ⟨i::ids,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|rest
      · exact hi
      · exact h y rest
    · simp [eq,hm]

theorem of_disjoint (h : Nat) (P : Nat → Prop) (f : Nat → Nat)
    (exclude : ∀ xs ys : List Nat, xs≠[] → xs.length≤h → xs.length=ys.length →
      (∀ a∈xs, P a) → (∀ b∈ys, P b) → (∀ a∈xs, a∉ys) →
      (xs.map f).sum=(ys.map f).sum → False) :
    RationalPowerOrder.BH h (fun x => ∃ i, P i ∧ f i=x) := by
  intro x y hx hy lenx leny eq
  obtain ⟨xs,px,mx⟩ := pull P f x hx
  obtain ⟨ys,py,my⟩ := pull P f y hy
  subst x
  subst y
  simp only [List.length_map] at lenx leny
  exact (cancel h P f exclude h (Nat.le_refl h) xs ys (by omega) (by omega) px py eq).map f

end Erdos41.IndexedBH
#print axioms Erdos41.IndexedBH.of_disjoint
