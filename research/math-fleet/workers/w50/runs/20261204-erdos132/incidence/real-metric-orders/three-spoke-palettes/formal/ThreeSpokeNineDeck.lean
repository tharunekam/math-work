import ThreeSpokeSixSlots

namespace Erdos132.ThreeSpokeSixSlots
open Finset Erdos132.QuadraticPalette Erdos132.ThreeSpokeProfiles

def pool (h : Shape) (q : Bool) : Finset Code := univ.filter (fun p=>eligible h q p=true)
def complete (h : Shape) (q : Bool) (T : Finset Code) : Bool :=
  decide (T.offDiag.filter (fun p=>adjacent h q p.1 p.2=false)=∅)

def hit (h : Shape) (q : Bool) (p z : Code) (d : K) : Bool :=
  decide (form h q (U h q p-U h q z) (V h q p-V h q z)=det h q*d)

def crossCount (q : Bool) (T : Finset Code) (d : K) : ℕ := ∑p∈T,
  [colour q p.1,colour q p.2.1,colour q p.2.2].count d

def score (h : Shape) (q : Bool) (T : Finset Code) (d : K) : ℕ :=
  [side h q,side h q,endSide h q].count d+crossCount q T d+
    (T.offDiag.filter (fun p=>hit h q p.1 p.2 d)).card/2

def edgeHistogram (h : Shape) (q : Bool) (T : Finset Code) : List ℕ :=
  (five q).map (score h q T)

def publishedRows (q : Bool) : List (List ℕ) :=
  if q then [[6,18,6,6,0]] else [[16,9,4,7,0],[15,9,6,6,0],[14,8,8,5,1]]

def validates (h : Shape) (q : Bool) : Bool :=
  decide (((pool h q).powersetCard 6).filter (fun T=>
    complete h q T=true ∧ edgeHistogram h q T∉publishedRows q)=∅)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem accepted (h : Shape) (q : Bool) : validates h q=true := by
  cases h <;> cases q <;> decide

theorem exact_profile (h : Shape) (q : Bool) (T : Finset Code) (sz : T.card=6)
    (allowed : ∀p∈T,eligible h q p=true)
    (compat : ∀p∈T,∀z∈T,p≠z→adjacent h q p z=true) :
    edgeHistogram h q T∈publishedRows q := by
  have incl : T⊆pool h q := fun p hp=>mem_filter.mpr ⟨mem_univ _,allowed p hp⟩
  have subset : T∈(pool h q).powersetCard 6 := mem_powersetCard.mpr ⟨incl,sz⟩
  have yes : complete h q T=true := by
    apply decide_eq_true
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨mem,bad⟩ := mem_filter.mp he
    obtain ⟨p,z,ne⟩ := mem_offDiag.mp mem
    have good := compat _ p _ z ne
    rw [good] at bad
    contradiction
  by_contra no
  have emp := of_decide_eq_true (accepted h q)
  have bad : T∈((pool h q).powersetCard 6).filter
      (fun W=>complete h q W=true ∧ edgeHistogram h q W∉publishedRows q) :=
    mem_filter.mpr ⟨subset,yes,no⟩
  rw [emp] at bad
  exact (notMem_empty T) bad

#print axioms accepted
#print axioms exact_profile
end Erdos132.ThreeSpokeSixSlots
