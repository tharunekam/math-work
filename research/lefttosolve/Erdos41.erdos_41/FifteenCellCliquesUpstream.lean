module
prelude
public import FifteenCellCliques
public import IntervalPacking

@[expose] public section
namespace Erdos41.FifteenCellCliquesUpstream

private theorem choose_identity (d : Nat) : 2*(d+1).choose 2=(d+1)*d := by
  induction d with
  | zero => decide
  | succ d ih =>
    change 2*((d+1)+1).choose (1+1)=((d+1)+1)*(d+1)
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith [ih]

theorem spread (a : Nat → Nat) (rising : StrictMono a)
    (valid : NtupleCondition (Set.range a) 3) : FifteenCellCliques.Spread a := by
  intro b d hp
  have h := IntervalPacking.enumeration_span rising valid b d
  have scaled := congrArg (fun x : Nat => (d+1)*x) (choose_identity d)
  change (d+1)*(2*(d+1).choose 2)=(d+1)*((d+1)*d) at scaled
  nlinarith [Nat.mul_le_mul_left 2 h]

theorem every_window (a : Nat → Nat) (rising : StrictMono a)
    (valid : NtupleCondition (Set.range a) 3) (k b : Nat) :
    ∃xs : List Nat,xs.length=2^k ∧ (∀x∈xs,b≤x ∧ x≤b+15^k) ∧
      xs.Pairwise (fun x y => x<y ∧ (y-x)^3<a y-a x) :=
  FifteenCellCliques.clique a (fun _ _ h => rising.monotone h) (spread a rising valid) k b

end Erdos41.FifteenCellCliquesUpstream
#print axioms Erdos41.FifteenCellCliquesUpstream.spread
#print axioms Erdos41.FifteenCellCliquesUpstream.every_window
