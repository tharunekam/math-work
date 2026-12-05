module

prelude
public import FrontierSearch

@[expose] public section

namespace Erdos41.FrontierSplitting

private theorem mono (p q : Nat → Bool) (imp : ∀ x, p x=true → q x=true) (d lo m : Nat)
    (h : FrontierSearch.allBits p d lo m=true) : FrontierSearch.allBits q d lo m=true := by
  induction d generalizing lo m with
  | zero =>
    by_cases hz : m=0
    · simp [FrontierSearch.allBits,hz]
    · simpa [FrontierSearch.allBits,hz] using imp lo (by simpa [FrontierSearch.allBits,hz] using h)
  | succ d ih =>
    by_cases hz : m=0
    · simp [FrontierSearch.allBits,hz]
    · let half := 2^d
      have ab := Bool.and_eq_true_iff.mp (show
        (FrontierSearch.allBits p d lo (m % 2^half) &&
         FrontierSearch.allBits p d (lo+half) (m >>> half))=true by
          simpa [FrontierSearch.allBits,hz,half] using h)
      simpa [FrontierSearch.allBits,hz,half] using
        (Bool.and_eq_true_iff.mpr ⟨ih _ _ ab.1,ih _ _ ab.2⟩)

/-- Partition a large certified search at a node. A finite list covers all
set bits, and the remaining subtree tests may be supplied independently. -/
theorem children_empty (block : List Nat → Nat) (deadline : Nat → Nat) (k depth : Nat)
    (r kids : List Nat)
    (cover : FrontierSearch.allBits (fun x => kids.contains x) ((deadline (depth+1)).log2+1)
       0 (FrontierSearch.available block (deadline (depth+1)) r)=true)
    (dead : kids.all (fun x => FrontierSearch.empty block deadline k (depth+1) (x::r))=true) :
    FrontierSearch.empty block deadline (k+1) depth r=true := by
  apply mono (fun x => kids.contains x) _ _ _ _ _ cover
  intro x hx
  exact List.all_eq_true.mp dead x (by simpa using hx)

end Erdos41.FrontierSplitting
#print axioms Erdos41.FrontierSplitting.children_empty
