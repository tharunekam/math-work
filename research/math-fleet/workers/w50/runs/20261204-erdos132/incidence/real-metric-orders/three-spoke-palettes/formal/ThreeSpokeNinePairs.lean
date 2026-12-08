import ThreeSpokeNineDeck
import ThreeSpokeSixSites

namespace Erdos132.ThreeSpokeSixSlots
open Finset Erdos132.PlanarGram Erdos132.QuadraticPalette Erdos132.ThreeSpokeProfiles

abbrev Node := Fin 3 ⊕ Code
def nodes (T : Finset Code) : Finset Node :=
  (univ : Finset (Fin 3)).image Sum.inl ∪ T.image Sum.inr

def spokeValue (q : Bool) (j : Fin 3) (p : Code) : K :=
  if j=0 then colour q p.1 else if j=1 then colour q p.2.1 else colour q p.2.2
def pinValue (h : Shape) (q : Bool) (i j : Fin 3) : K :=
  if i=0 ∨ j=0 then side h q else endSide h q

def nodeHit (h : Shape) (q : Bool) (d : K) : Node→Node→Bool
  | .inl i,.inl j => decide (pinValue h q i j=d)
  | .inl i,.inr p => decide (spokeValue q i p=d)
  | .inr p,.inl i => decide (spokeValue q i p=d)
  | .inr p,.inr z => hit h q p z d

def nodeCount (h : Shape) (q : Bool) (T : Finset Code) (d : K) : ℕ :=
  ((nodes T).offDiag.filter (fun e=>nodeHit h q d e.1 e.2)).card/2

def rawHistogram (h : Shape) (q : Bool) (T : Finset Code) : List ℕ := (five q).map (nodeCount h q T)
def confirms (h : Shape) (q : Bool) : Bool := decide (((pool h q).powersetCard 6).filter
  (fun T=>complete h q T=true ∧ rawHistogram h q T≠edgeHistogram h q T)=∅)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem counted (h : Shape) (q : Bool) : confirms h q=true := by
  cases h <;> cases q <;> decide

theorem raw_score (h : Shape) (q : Bool) (T : Finset Code) (sz : T.card=6)
    (inc : T⊆pool h q) (cl : complete h q T=true) :
    rawHistogram h q T=edgeHistogram h q T := by
  by_contra no
  have emp := of_decide_eq_true (counted h q)
  have bad : T∈((pool h q).powersetCard 6).filter
      (fun W=>complete h q W=true ∧ rawHistogram h q W≠edgeHistogram h q W) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inc,sz⟩,cl,no⟩
  rw [emp] at bad
  exact (notMem_empty T) bad

theorem hit_iff {s : ℝ} {h : Shape} {q : Bool} {o a b x y : Plane} {p z : Code}
    (pins : Pins s h q o a b) (r : Spoke s q o a b x p) (t : Spoke s q o a b y z) (d : K) :
    hit h q p z d=true ↔ lengthSq s x y=ev d := by
  have nz : det h q≠0 := by cases h <;> cases q <;> decide
  have dn : ev (det h q)≠0 := fun n=>nz (ev_inj (n.trans (map_zero ev).symm))
  have formEq := Spoke.pair_identity pins r t
  constructor
  · intro ht
    have algebra : form h q (U h q p-U h q z) (V h q p-V h q z)=det h q*d :=
      of_decide_eq_true ht
    have value := congrArg ev algebra
    rw [formEq,map_mul] at value
    exact mul_left_cancel₀ dn value
  · intro val
    apply decide_eq_true
    apply ev_inj
    rw [formEq,val,map_mul]

#print axioms counted
#print axioms raw_score
#print axioms hit_iff
end Erdos132.ThreeSpokeSixSlots
