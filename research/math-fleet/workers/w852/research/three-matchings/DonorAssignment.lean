import MatchingSemantics
import PrivateDistance

namespace ThreeMatching

/-- The residue class of the selected anchor hits the indicated donor site. -/
def Hits (row anchor : Nat → Nat) (donor edge : Nat) : Prop :=
  donor % row edge = anchor edge % row edge

def FitsBlock (row anchor : Nat → Nat) (donor block : Nat) : Prop :=
  ∀ i : Fin 3, Hits row anchor donor (3 * block + i.val)

private theorem hits_of_member {row anchor : Nat → Nat} {d i block : Nat}
    (fits : FitsBlock row anchor d block) (member : InBlock row anchor i block) :
    Hits row anchor d i := by
  have transfer {j : Nat} (same : SameEdge row anchor i j) (hit : Hits row anchor d j) :
      Hits row anchor d i := by
    obtain ⟨hr, ha⟩ := same
    simpa only [Hits, hr, ha] using hit
  rcases member with h | h | h
  · exact transfer h (fits 0)
  · exact transfer h (fits 1)
  · exact transfer h (fits 2)

/-- Two distinct donors cannot share an entire three-edge candidate matching:
its first two prime rows already determine the donor in the interval. -/
theorem not_contained_of_spacing {row anchor : Nat → Nat} {lo width d e left right : Nat}
    (db : lo ≤ d ∧ d < lo + width) (eb : lo ≤ e ∧ e < lo + width) (ne : d ≠ e)
    (gap : width ≤ Nat.lcm (row (3*left)) (row (3*left+1)))
    (forD : FitsBlock row anchor d left) (forE : FitsBlock row anchor e right) :
    ¬ Contained row anchor left right := by
  intro h
  have e0 := hits_of_member forE h.1
  have e1 := hits_of_member forE h.2.1
  have d0 : Hits row anchor d (3*left) := forD 0
  have d1 : Hits row anchor d (3*left+1) := forD 1
  exact ne (PrivateDistance.unique_double_class gap db.1 db.2 eb.1 eb.2
    (Eq.trans d0 (Eq.symm e0)) (Eq.trans d1 (Eq.symm e1)))

/-- Three sites with three candidate prime–anchor edges each admit simultaneous
assignments at distinct rows and distinct anchors. The lcm inequalities express
the arithmetic separation needed of the reserve rows. -/
theorem three_donor_assignment (row anchor : Nat → Nat) (lo width d e f : Nat)
    (db : lo ≤ d ∧ d < lo + width) (eb : lo ≤ e ∧ e < lo + width)
    (fb : lo ≤ f ∧ f < lo + width) (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f)
    (gap0 : width ≤ Nat.lcm (row 0) (row 1))
    (gap1 : width ≤ Nat.lcm (row 3) (row 4))
    (m0 : Matching row anchor 0) (m1 : Matching row anchor 1) (m2 : Matching row anchor 2)
    (hd : FitsBlock row anchor d 0) (he : FitsBlock row anchor e 1)
    (hf : FitsBlock row anchor f 2) :
    ∃ i j k : Fin 3, Apart row anchor i.val (3+j.val) ∧
      Apart row anchor i.val (6+k.val) ∧ Apart row anchor (3+j.val) (6+k.val) ∧
      Hits row anchor d i.val ∧ Hits row anchor e (3+j.val) ∧
      Hits row anchor f (6+k.val) := by
  have ab := not_contained_of_spacing (left := 0) (right := 1) db eb de gap0 hd he
  have ac := not_contained_of_spacing (left := 0) (right := 2) db fb df gap0 hd hf
  have bc := not_contained_of_spacing (left := 1) (right := 2) eb fb ef gap1 he hf
  obtain ⟨i,j,k,hij,hik,hjk⟩ := rainbow_of_three_matchings row anchor m0 m1 m2 ab ac bc
  refine ⟨i,j,k,hij,hik,hjk,?_,he j,hf k⟩
  simpa only [Nat.mul_zero, Nat.zero_add] using hd i

#print axioms not_contained_of_spacing
#print axioms three_donor_assignment
end ThreeMatching
