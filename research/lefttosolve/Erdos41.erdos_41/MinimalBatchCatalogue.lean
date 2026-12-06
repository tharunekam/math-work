module
prelude
public import Init

@[expose] public section
namespace Erdos41.MinimalBatchCatalogue

/-- Positive and negative triple slots used by an integer coefficient. -/
def positive (c : Int) : Nat := c.toNat
def negative (c : Int) : Nat := (-c).toNat

def digits : List Int := [-3,-2,-1,1,2,3]

/-- Enumerate full-support signed vectors subject to both slot budgets. -/
def words : Nat → Nat → Nat → List (List Int)
  | 0,_,_ => [[]]
  | r+1,p,q =>
    if p+q<r+1 then [] else
    digits.flatMap fun c =>
      if positive c≤p ∧ negative c≤q then
        (words r (p-positive c) (q-negative c)).map (c::·)
      else []

def allSuffixNonnegative : List Int → Bool
  | [] => true
  | c::cs => decide (0≤c+cs.sum) && allSuffixNonnegative cs

def retain (v : List Int) : Bool :=
  decide (0<v.getLast?.getD 0) &&
    !(decide ((v.map positive).sum=3) && allSuffixNonnegative v)

def catalogue (r : Nat) : List (List Int) := (words r 3 3).filter retain

theorem beyond_six (r : Nat) (large : 6<r) : catalogue r=[] := by
  cases r with
  | zero => omega
  | succ r =>
    have gt : 3+3<r+1 := by omega
    simp [catalogue,words,gt]

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem table :
    [(catalogue 2).length,(catalogue 3).length,(catalogue 4).length,
      (catalogue 5).length,(catalogue 6).length]=[7,15,20,15,5] := by decide +kernel

end Erdos41.MinimalBatchCatalogue
#print axioms Erdos41.MinimalBatchCatalogue.beyond_six
#print axioms Erdos41.MinimalBatchCatalogue.table
