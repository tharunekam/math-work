module
public import TriangleZip
public import ProfileRules
public section

namespace Erdos132.Coverage.TriangleOutcomes
open Erdos132.Coverage Erdos132.Coverage.Catalogue
open Erdos132.Coverage.ProfileGraph Erdos132.Coverage.ProfileRules
open Erdos132.Coverage.TriangleJoin

@[expose] def incoming (t : Triple) (v : Fin 3) (i : Fin 6) : Fin 4 :=
  digit (if v = 0 then t.x.val else if v = 1 then t.y.val else t.z.val) i.val

@[expose] def cross (t : Triple) (a b : Fin 3) : Fin 4 :=
  if a = 0 then (if b = 1 then t.xy else t.xz) else t.yz

@[expose] def accepted (excluded : Id → Bool) (w : Nat) : Bool :=
  excluded (modelId w) || (kept (modelId w) && (sites (modelId w) == 9))

@[expose] def check (parent : Nat) (excluded : Id → Bool) (t : Triple) (w : Nat) : Bool :=
  accepted excluded w && decide (PartialValid (t:=3) (by decide)
    (sites (modelId w)) parent (codes (modelId w)) w
    (fun v i => some (incoming t v i)) (cross t))

/-- Every triple of profiles passing its three pair conditions has either
a verified obstruction or a full-size retained nine-site representative. -/
theorem classify (profiles : List Profile) (a : Adjacency) (parent : Nat)
    (excluded : Id → Bool) (words : List Nat)
    (hv : verifyList (check parent excluded) (triangles profiles a) words = true)
    (t : Triple) (hroot : t.x ∈ profiles) (h : compatible a t) :
    ∃ w, (excluded (modelId w) = true ∨ (kept (modelId w) = true ∧ sites (modelId w) = 9)) ∧
      FullValid (t:=3) (by decide) (sites (modelId w)) parent (codes (modelId w)) w
        (incoming t) (cross t) := by
  obtain ⟨w,okay⟩ := classified_of_check profiles a (check parent excluded) words hv t hroot h
  obtain ⟨allowed,ev⟩ := Bool.and_eq_true_iff.mp okay
  refine ⟨w,?_,fullValid (of_decide_eq_true ev) ?_⟩
  · simpa [accepted] using allowed
  · intro v i c eq
    simpa using eq

end Erdos132.Coverage.TriangleOutcomes
#print axioms Erdos132.Coverage.TriangleOutcomes.classify
