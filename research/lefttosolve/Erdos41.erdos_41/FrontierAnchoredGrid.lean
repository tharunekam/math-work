module
prelude
public import FrontierCachedCollision

@[expose] public section
namespace Erdos41.FrontierAnchoredGrid

/-- With no negative summands the stored coefficient is the entire old
three-sum mask. The reference and cached masks agree at every position. -/
theorem sums_iff (s : FrontierCachedGrid.Grid) (cap z : Nat) (r : List Nat)
    (valid : FrontierCachedGrid.Matches s cap r) (bound : ∀a∈r,a≤cap) :
    s.a30.testBit z=true ↔ (FrontierBitset.old3 r).testBit z=true := by
  change (FrontierCachedGrid.get s 3 0).testBit z=true ↔ _
  rw [valid 3 0 (by decide) (by decide)]
  have spec := FrontierSignedTable.difference_iff cap r 3 0 z bound
  simp only [Nat.zero_mul,Nat.add_zero] at spec
  rw [spec]
  constructor
  · rintro ⟨u,v,hu,hv,hl,hm,e⟩
    have shape : ∃a b c,u=[a,b,c] := ⟨_,_,_,List.eq_getElem_of_length_eq_three u hl⟩
    obtain ⟨a,b,c,rfl⟩ := shape
    have ev : v=[] := List.length_eq_zero_iff.mp hm
    subst v
    have eq : z=a+b+c := by simpa [Nat.add_assoc] using e
    rw [eq]
    exact FrontierInsertionIff.triple_hit _ (hu a (by simp)) (hu b (by simp)) (hu c (by simp))
  · intro hit
    obtain ⟨a,ha,b,hb,c,hc,eq⟩ := FrontierBitset.old3_witness r z hit
    refine ⟨[a,b,c],[],?_,by simp,rfl,rfl,by simpa [Nat.add_assoc] using eq⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> assumption

/-- Check an arbitrary fresh candidate against a cached B₃ row, including
candidates below a preloaded anchor. -/
def clear (s : FrontierCachedGrid.Grid) (cap x : Nat) : Bool :=
  !((s.a32 >>> (2*cap)).testBit x ||
    (s.a31 >>> cap).testBit (2*x) || s.a30.testBit (3*x))

private theorem bool_eq {a b : Bool} (h : a=true ↔ b=true) : a=b := by
  cases a <;> cases b <;> simp_all

theorem clear_iff (s : FrontierCachedGrid.Grid) (cap x seed : Nat) (r : List Nat)
    (valid : FrontierCachedGrid.Matches s cap r) (bound : ∀a∈r,a≤cap)
    (old : PrefixTransplant.B3 (fun a => a∈r)) (nonempty : seed∈r) (fresh : x∉r) :
    clear s cap x=true ↔ PrefixTransplant.B3 (fun a => a∈x::r) := by
  rw [FrontierInsertionIff.insert_any_iff r x seed nonempty old fresh]
  simp only [clear,bool_eq (FrontierCachedCollision.one_iff s cap x r valid bound),
    bool_eq (FrontierCachedCollision.two_iff s cap x r valid bound),
    bool_eq (sums_iff s cap (3*x) r valid bound),Bool.not_eq_true',Bool.or_eq_false_iff]
  exact and_assoc

end Erdos41.FrontierAnchoredGrid
#print axioms Erdos41.FrontierAnchoredGrid.sums_iff
#print axioms Erdos41.FrontierAnchoredGrid.clear_iff
