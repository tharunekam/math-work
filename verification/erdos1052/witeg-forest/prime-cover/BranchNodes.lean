module
prelude
public import FinalForest
@[expose] public section
namespace WitegBranchNodes
open WitegForest

/-- Enumerate exactly the children of an unpruned node at the effective slab.
`none` retains an incomplete tag-consumption failure for the traversal. -/
def children (w L : Nat) (s : State) : List (Option State) :=
  let pool := s.tags.prod
  let choices := WitegFiniteAbundance.admissibleChoices pool
    (WitegFiniteAbundance.slabCandidates L w s.tags (WitegDonorFilter.permitted w))
  choices.map fun chosen =>
    let left := pool / (chosen.map Prod.snd).prod
    let (remainder, keep) := consume s.tags left
    let ps := chosen.map Prod.fst
    if remainder != 1 then none else
      some ⟨2*L,(ps++keep).mergeSort,s.ratio.mul (Fraction.product (ps.map factor))⟩

/-- An internal dispatch uses precisely this enumeration, with exactly the
slab jump of the executed code. -/
theorem dispatch_children {c : Config} {s : State} {next : List (Option State)}
    (h : dispatch c s = .children next) :
    children c.w (WitegSlabJump.jump s.lower (s.ratio.num*target.den)
      (s.ratio.den*target.num)) s = next := by
  unfold dispatch at h
  dsimp only at h
  repeat first | exact WitegTreeTraversal.Decision.children.inj h | contradiction | split at h

/-- The finite key carries both coordinates of the fraction without quotient
identification, plus the complete ordered tag list. The empty key denotes a
failed allocation. -/
def key : Option State → List Nat
  | none => []
  | some s => s.lower :: s.ratio.num :: s.ratio.den :: s.tags

def decode : List Nat → Option State
  | l :: x :: y :: qs => some ⟨l,qs,⟨x,y⟩⟩
  | _ => none

theorem decode_key (s : Option State) : decode (key s) = s := by
  cases s <;> rfl

theorem recover_children {w L : Nat} {s : State} {ks : List (List Nat)}
    (h : (children w L s).map key = ks) : children w L s = ks.map decode := by
  rw [← h, List.map_map]
  induction children w L s with
  | nil => rfl
  | cons a l ih => simpa only [List.map_cons, Function.comp_apply, decode_key] using congrArg (List.cons a) ih

end WitegBranchNodes
