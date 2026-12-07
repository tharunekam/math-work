module
public import CoverageRooted
public import ReducedExcluded
public section

namespace Erdos132.Amalgamation
open Erdos132.Coverage Erdos132.Coverage.Catalogue

structure Block where
  /-- Number of old sites before adding the last vertex. -/
  oldSize : Nat
  oldCode : Nat
  /-- True for smaller-anchor induction, false for the final two-deletion charts. -/
  anchorStep : Bool
  parents : Array Nat
  slots : Array Nat
  back : Array Nat
  allowed : List Nat
  /-- Zero records membership in allowed. A positive entry is one plus
  a complete rooted embedding certificate encoding its source catalogue ID. -/
  witnesses : Array Nat

@[expose] def row (b : Block) (index hue : Nat) : Nat :=
  let previous := b.parents[index]!
  if b.anchorStep then
    (List.range b.oldSize).foldl (fun z j =>
      let colour := if j+1=b.oldSize then hue else b.back[(digit previous j).val]!
      z + 4^(b.slots[j]!) * colour) 0
  else previous + 4^(b.oldSize-1)*hue

@[expose] def forbidden (i : Id) : Bool :=
  ReducedExcluded.excluded i || (sites i == 6 && decide (524 ≤ i.val ∧ i.val ≤ 5358))

@[expose] def permitted (b : Block) (i : Id) : Bool :=
  forbidden i || (!b.anchorStep && kept i && sites i == b.oldSize+1)

@[expose] def check (b : Block) (i hue : Nat) : Bool :=
  let v := b.witnesses[4*i+hue]!
  if v=0 then b.anchorStep && decide (row b i hue ∈ b.allowed)
  else
    let w := v-1
    let j := Batch.pick (by decide : 0<5525) w
    permitted b j && decide (RootValid (sites j) b.oldSize b.oldCode (row b i hue) (codes j) w)

@[expose] def coordinateTest (b : Block) (i c : Nat) : Bool :=
  decide (∀ j : Fin b.oldSize,
    (digit (row b i c) b.slots[j.val]!).val =
      if j.val+1=b.oldSize then c else b.back[(digit b.parents[i]! j.val).val]!)

@[expose] def layoutTest (b : Block) : Bool :=
  decide (∀ i : Fin b.oldSize, ∃ j : Fin b.oldSize, b.slots[j.val]! = i.val)

@[expose] def page (b : Block) (lo count : Nat) : Bool :=
  (List.range count).all fun j => (List.range 4).all fun c => coordinateTest b (lo+j) c && check b (lo+j) c

theorem page_sound (b : Block) {lo count : Nat} (h : page b lo count=true)
    (j : Fin count) (c : Fin 4) :
    coordinateTest b (lo+j.val) c.val=true ∧ check b (lo+j.val) c.val=true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt))
    c.val (List.mem_range.mpr c.isLt))

theorem recover (b : Block) (i c : Nat) (h : check b i c=true) :
    (b.anchorStep=true ∧ row b i c∈b.allowed) ∨
    ∃ j : Id, permitted b j=true ∧ ∃ w : Nat,
      RootValid (sites j) b.oldSize b.oldCode (row b i c) (codes j) w := by
  dsimp only [check] at h
  split at h
  · obtain ⟨mode,member⟩ := Bool.and_eq_true_iff.mp h
    exact Or.inl ⟨mode,of_decide_eq_true member⟩
  · obtain ⟨kind,good⟩ := Bool.and_eq_true_iff.mp h
    exact Or.inr ⟨_,kind,_,of_decide_eq_true good⟩

end Erdos132.Amalgamation
#print axioms Erdos132.Amalgamation.page_sound
#print axioms Erdos132.Amalgamation.recover
