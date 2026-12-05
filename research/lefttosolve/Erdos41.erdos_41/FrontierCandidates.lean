module

prelude
public import FrontierSplitting
public import FrontierExactBitset

@[expose] public section

namespace Erdos41.FrontierCandidates

/-- Search one-copy survivors and test the exact two-copy rule only at their set bits. -/
def empty (deadline : Nat → Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | k+1, depth, row =>
    let cap := deadline (depth+1)
    let t := FrontierExactBitset.twiceMask row
    let blocked := FrontierBitset.rightShiftUnion t row
    let available := FrontierSearch.available (fun _ => blocked) cap row
    FrontierSearch.allBits (fun x => t.testBit (2*x) || empty deadline k (depth+1) (x::row))
      (cap.log2+1) 0 available

theorem refutes {P : Nat → Prop} (hP : PrefixTransplant.B3 P)
    (deadline : Nat → Nat) (k depth : Nat) (r xs : List Nat) (he : empty deadline k depth r=true)
    (hr : PrefixTransplant.Supported P r) (hxs : PrefixTransplant.Supported P xs)
    (hlen : xs.length=k) (hfit : RootedFrontier.Follows deadline depth r xs) : False := by
  induction k generalizing depth r xs with
  | zero => simp [empty] at he
  | succ k ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨above,hcap,hf⟩ := hfit
      have hx := hxs x (by simp)
      have hnew : x ∉ r := fun h => Nat.lt_irrefl _ (above x h)
      have hsingle : (FrontierBitset.blocked r).testBit x=false := by
        cases h : (FrontierBitset.blocked r).testBit x with
        | false => rfl
        | true => exact False.elim (FrontierBitset.blocked_excludes hP r hr x hnew h hx)
      have hdouble : (FrontierExactBitset.twiceMask r).testBit (2*x)=false := by
        cases h : (FrontierExactBitset.twiceMask r).testBit (2*x) with
        | false => rfl
        | true => exact False.elim (FrontierExactBitset.twice_excludes hP r hr x hnew h hx)
      have certified := FrontierSearch.at_bit
        (fun y => (FrontierExactBitset.twiceMask r).testBit (2*y) || empty deadline k (depth+1) (y::r))
        ((deadline (depth+1)).log2+1) 0 _ x
        (Nat.lt_of_le_of_lt hcap Nat.lt_log2_self)
        (FrontierSearch.available_hit FrontierBitset.blocked _ r x hcap above hsingle) he
      apply ih (depth+1) (x::r) xs (by simpa [hdouble] using certified) _ _ (by simpa using hlen) hf
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hx
        · exact hr a ha
      · exact fun a ha => hxs a (List.mem_cons_of_mem _ ha)

/-- Split an exact search at a finite set of candidate children. The cover
may discard every candidate rejected by the two-copy mask before listing
the recursive subproblems. -/
theorem children_empty (deadline : Nat → Nat) (k depth : Nat) (row kids : List Nat)
    (cover : FrontierSearch.allBits
      (fun x => (FrontierExactBitset.twiceMask row).testBit (2*x) || kids.contains x)
      ((deadline (depth+1)).log2+1) 0
      (FrontierSearch.available FrontierBitset.blocked (deadline (depth+1)) row)=true)
    (dead : kids.all (fun x => empty deadline k (depth+1) (x::row))=true) :
    empty deadline (k+1) depth row=true := by
  apply FrontierSplitting.mono
    (fun x => (FrontierExactBitset.twiceMask row).testBit (2*x) || kids.contains x) _ _ _ _ _ cover
  intro x hx
  cases hd : (FrontierExactBitset.twiceMask row).testBit (2*x) with
  | true => simp
  | false =>
    have mem : x∈kids := by simpa [hd] using hx
    simpa [hd] using List.all_eq_true.mp dead x mem

end Erdos41.FrontierCandidates
#print axioms Erdos41.FrontierCandidates.refutes
#print axioms Erdos41.FrontierCandidates.children_empty
