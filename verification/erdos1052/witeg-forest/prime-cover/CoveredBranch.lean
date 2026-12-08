module
prelude
public import BranchNodes
public import PrimeFloorSound
public import TinySort
@[expose] public section
namespace WitegCoveredBranch
open WitegPrimePoolCover WitegBranchNodes WitegForest WitegFiniteAbundance

def next (L : Nat) (s : State) (chosen : List Pair) : Option State :=
  let left := s.tags.prod / (chosen.map Prod.snd).prod
  let (rest,tags) := consume s.tags left
  let ps := chosen.map Prod.fst
  if rest != 1 then none else
    some ⟨2*L,(ps++tags).mergeSort,s.ratio.mul (Fraction.product (ps.map factor))⟩

def coveredChildren (L : Nat) (s : State) (slab : List Entry) : List (Option State) :=
  (admissibleChoices s.tags.prod (survivors slab)).map fun chosen =>
    let left := s.tags.prod / (chosen.map Prod.snd).prod
    let (rest,tags) := consume s.tags left
    let ps := chosen.map Prod.fst
    if rest != 1 then none else
      some ⟨2*L,(ps++tags).mergeSort,s.ratio.mul (Fraction.product (ps.map factor))⟩

theorem child_mem {L : Nat} {s : State} {slab : List Entry} {chosen : List Pair}
    (choice : chosen ∈ admissibleChoices s.tags.prod (survivors slab)) :
    next L s chosen ∈ coveredChildren L s slab := List.mem_map.mpr ⟨_,choice,rfl⟩

theorem recover {L : Nat} {s : State} {slab : List Entry} {ks : List (List Nat)}
    (h : (coveredChildren L s slab).map key = ks) : coveredChildren L s slab = ks.map decode := by
  rw [← h, List.map_map]
  induction coveredChildren L s slab with
  | nil => rfl
  | cons a l ih => simpa only [List.map_cons, Function.comp_apply, decode_key] using congrArg (List.cons a) ih
end WitegCoveredBranch
