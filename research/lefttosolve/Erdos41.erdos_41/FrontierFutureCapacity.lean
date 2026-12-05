module

prelude
public import FrontierInsertionIff
public import Init.Data.List.Perm
public import Init.Data.List.Sublist

@[expose] public section

namespace Erdos41.FrontierFutureCapacity

/-- New values at most cap that satisfy an additional search predicate and all
three necessary collision tests against the currently prescribed anchors. -/
def choices (r : List Nat) (cap : Nat) (pool : Nat → Bool) : List Nat :=
  (List.range (cap+1)).filter fun x =>
    decide (x∉r) && pool x && !((FrontierBitset.blocked r).testBit x) &&
      !((FrontierExactBitset.twiceMask r).testBit (2*x)) &&
      !((FrontierBitset.old3 r).testBit (3*x))

theorem choice_mem {P : Nat → Prop} (hp : PrefixTransplant.B3 P)
    (r : List Nat) (hr : PrefixTransplant.Supported P r) (cap x : Nat)
    (pool : Nat → Bool) (permitted : pool x=true) (hx : P x)
    (fresh : x∉r) (limit : x≤cap) : x∈choices r cap pool := by
  have one : (FrontierBitset.blocked r).testBit x=false := by
    cases h : (FrontierBitset.blocked r).testBit x with
    | false => rfl
    | true => exact False.elim (FrontierBitset.blocked_excludes hp r hr x fresh h hx)
  have two : (FrontierExactBitset.twiceMask r).testBit (2*x)=false := by
    cases h : (FrontierExactBitset.twiceMask r).testBit (2*x) with
    | false => rfl
    | true => exact False.elim (FrontierExactBitset.twice_excludes hp r hr x fresh h hx)
  have three : (FrontierBitset.old3 r).testBit (3*x)=false := by
    cases h : (FrontierBitset.old3 r).testBit (3*x) with
    | false => rfl
    | true => exact False.elim (FrontierInsertionIff.three_excludes hp r hr x fresh h hx)
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    by simp [fresh, permitted, one, two, three]⟩

def below (r : List Nat) (cap : Nat) : List Nat :=
  r.filter fun x => decide (x≤cap)

/-- Every distinct collection of supported values below a deadline is covered
by the anchors already below it and the individually legal fresh choices. -/
theorem capacity {P : Nat → Prop} (hp : PrefixTransplant.B3 P) (r ys : List Nat)
    (hr : PrefixTransplant.Supported P r) (hy : PrefixTransplant.Supported P ys)
    (nd : ys.Nodup) (cap : Nat) (pool : Nat → Bool)
    (limited : ∀x∈ys,x≤cap) (allowed : ∀x∈ys,x∉r → pool x=true) :
    ys.length ≤ (below r cap).length + (choices r cap pool).length := by
  have cover : ys ⊆ below r cap ++ choices r cap pool := by
    intro x h
    apply List.mem_append.mpr
    by_cases old : x∈r
    · exact Or.inl (List.mem_filter.mpr ⟨old,by simp [limited x h]⟩)
    · exact Or.inr (choice_mem hp r hr cap x pool (allowed x h old) (hy x h) old (limited x h))
  simpa only [List.length_append] using nd.length_le_of_subset cover

/-- A future prefix with j terms before a deadline must have enough choices
there, even if the fixed anchors occur after some of the terms to be inserted.
The minimum accounts simultaneously for legal values and remaining slots. -/
theorem rank_capacity {P : Nat → Prop} (hp : PrefixTransplant.B3 P)
    (r target extras : List Nat) (hr : PrefixTransplant.Supported P r)
    (ht : PrefixTransplant.Supported P target) (nd : target.Nodup)
    (j cap slots : Nat) (length_ok : j≤target.length) (fuel : extras.length≤slots)
    (pool : Nat → Bool) (allowed : ∀x∈extras,pool x=true)
    (cover : ∀x∈target,x∉r → x∈extras)
    (limited : ∀x∈target.take j,x≤cap) :
    j ≤ (below r cap).length + min slots (choices r cap pool).length := by
  have sub := List.take_sublist j target
  have nd' : (target.take j).Nodup := List.Nodup.sublist sub nd
  have len : (target.take j).length=j := by simp [List.length_take,Nat.min_eq_left length_ok]
  have first := capacity hp r (target.take j) hr
    (fun x hx => ht x (List.mem_of_mem_take hx)) nd' cap pool limited
    (fun x hx fresh => allowed x (cover x (List.mem_of_mem_take hx) fresh))
  have second : target.take j ⊆ below r cap ++ extras := by
    intro x hx
    apply List.mem_append.mpr
    by_cases old : x∈r
    · exact Or.inl (List.mem_filter.mpr ⟨old,by simp [limited x hx]⟩)
    · exact Or.inr (cover x (List.mem_of_mem_take hx) old)
  have useSlots := nd'.length_le_of_subset second
  rw [List.length_append,len] at useSlots
  rw [len] at first
  omega

end Erdos41.FrontierFutureCapacity
#print axioms Erdos41.FrontierFutureCapacity.choice_mem
#print axioms Erdos41.FrontierFutureCapacity.capacity
#print axioms Erdos41.FrontierFutureCapacity.rank_capacity
