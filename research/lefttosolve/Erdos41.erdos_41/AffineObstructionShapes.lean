module
prelude
public import Init
public import Init.Omega

@[expose] public section
namespace Erdos41.AffineObstructionShapes

def words (m : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range m).flatMap (fun a => (words m k).map (a::·))

theorem word_mem (m : Nat) (s : List Nat) (bounded : ∀a∈s,a<m) : s∈words m s.length := by
  induction s with
  | nil => simp [words]
  | cons a s ih =>
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (bounded a List.mem_cons_self),?_⟩
    exact List.mem_map.mpr ⟨s,ih (fun z hz => bounded z (List.mem_cons_of_mem a hz)),rfl⟩

/-- Six clears each allowable multiplicity denominator, so identical
primitive rational forms have identical vectors even if padded differently. -/
def coefficients (m k : Nat) (p q : List Nat) : List Int :=
  (List.range m).map (fun i => ((6/k : Nat) : Int) * ((p.count i : Int)-(q.count i : Int)))

def forms (m : Nat) : List (List Int) :=
  ([1,2,3] : List Nat).flatMap (fun k =>
    (words m 3).flatMap (fun p => (words m (3-k)).map (fun q => coefficients m k p q)))

theorem expression_mem (m k : Nat) (p q : List Nat) (hk : k∈[1,2,3])
    (hp : p.length=3) (hq : q.length=3-k) (pm : ∀a∈p,a<m) (qm : ∀a∈q,a<m) :
    coefficients m k p q∈forms m := by
  apply List.mem_flatMap.mpr
  refine ⟨k,hk,List.mem_flatMap.mpr ⟨p,?_,List.mem_map.mpr ⟨q,?_,rfl⟩⟩⟩
  · simpa only [hp] using word_mem m p pm
  · simpa only [hq] using word_mem m q qm

def unique : List (List Int) → List (List Int)
  | [] => []
  | v::vs =>
    let rest := unique vs
    if v∈rest then rest else v::rest

def full (m : Nat) : List (List Int) :=
  unique ((forms m).filter (fun v => v.all (fun z => decide (z≠0))))

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-- Exact coefficients of the ternary obstruction count in the basis
binomial(m,j), grouped by the full nonzero support on j labelled sites. -/
theorem support_counts :
    [1,2,3,4,5].map (fun m => (full m).length)=[1,9,19,20,10] := by decide +kernel

end Erdos41.AffineObstructionShapes
#print axioms Erdos41.AffineObstructionShapes.expression_mem
#print axioms Erdos41.AffineObstructionShapes.support_counts
