module
prelude
public import FrontierCachedGrid
public import FrontierInsertionIff

@[expose] public section
namespace Erdos41.FrontierCachedCollision

private theorem three (l : List Nat) (h : l.length=3) : ∃a b c, l=[a,b,c] :=
  ⟨_,_,_,List.eq_getElem_of_length_eq_three l h⟩

private theorem two (l : List Nat) (h : l.length=2) : ∃a b, l=[a,b] :=
  ⟨_,_,List.eq_getElem_of_length_eq_two l h⟩

private theorem support3 {r : List Nat} {a b c : Nat} (ha : a∈r) (hb : b∈r) (hc : c∈r) :
    ∀z∈[a,b,c], z∈r := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

/-- The single-candidate mask is the (3,2) cached coefficient shifted back by
two ceilings, for every possible natural candidate. -/
theorem one_iff (s : FrontierCachedGrid.Grid) (cap x : Nat) (r : List Nat)
    (valid : FrontierCachedGrid.Matches s cap r) (bound : ∀a∈r, a≤cap) :
    (s.a32 >>> (2*cap)).testBit x=true ↔ (FrontierBitset.blocked r).testBit x=true := by
  rw [Nat.testBit_shiftRight]
  change (FrontierCachedGrid.get s 3 2).testBit (2*cap+x)=true ↔ _
  rw [valid 3 2 (by decide) (by decide),Nat.add_comm (2*cap) x,
    FrontierSignedTable.difference_iff cap r 3 2 x bound]
  constructor
  · rintro ⟨u,v,hu,hv,hl,hm,he⟩
    obtain ⟨c,d,e,rfl⟩ := three u hl
    obtain ⟨a,b,rfl⟩ := two v hm
    exact FrontierInsertionIff.single_hit _ _ (hv a (by simp)) (hv b (by simp))
      (hu c (by simp)) (hu d (by simp)) (hu e (by simp)) (by simpa [Nat.add_assoc] using he)
  · intro h
    obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,eq⟩ := FrontierBitset.blocked_witness r x h
    refine ⟨[c,d,e],[a,b],support3 hc hd he,?_,rfl,rfl,by simpa [Nat.add_assoc] using eq⟩
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> assumption

/-- The entire two-copy mask is obtained from the (3,1) coefficient. -/
theorem two_iff (s : FrontierCachedGrid.Grid) (cap x : Nat) (r : List Nat)
    (valid : FrontierCachedGrid.Matches s cap r) (bound : ∀a∈r, a≤cap) :
    (s.a31 >>> cap).testBit (2*x)=true ↔ (FrontierExactBitset.twiceMask r).testBit (2*x)=true := by
  rw [Nat.testBit_shiftRight]
  change (FrontierCachedGrid.get s 3 1).testBit (cap+2*x)=true ↔ _
  rw [valid 3 1 (by decide) (by decide),Nat.add_comm cap (2*x)]
  have exactCoeff := FrontierSignedTable.difference_iff cap r 3 1 (2*x) bound
  simp only [Nat.one_mul] at exactCoeff
  rw [exactCoeff]
  constructor
  · rintro ⟨u,v,hu,hv,hl,hm,eq⟩
    obtain ⟨c,d,e,rfl⟩ := three u hl
    have one : ∃ a, v=[a] := ⟨_,List.eq_getElem_of_length_eq_one v hm⟩
    obtain ⟨a,rfl⟩ := one
    exact FrontierInsertionIff.double_hit _ _ (hv a (by simp))
      (hu c (by simp)) (hu d (by simp)) (hu e (by simp)) (by simpa [Nat.add_assoc] using eq)
  · intro h
    obtain ⟨a,ha,b⟩ := FrontierBitset.right_witness (FrontierBitset.old3 r) r (2*x) h
    obtain ⟨c,hc,d,hd,e,he,eq⟩ := FrontierBitset.old3_witness r (a+2*x) b
    exact ⟨[c,d,e],[a],support3 hc hd he,fun z hz => by simpa [List.mem_singleton.mp hz] using ha,
      rfl,rfl,by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega⟩

end Erdos41.FrontierCachedCollision
#print axioms Erdos41.FrontierCachedCollision.one_iff
#print axioms Erdos41.FrontierCachedCollision.two_iff
