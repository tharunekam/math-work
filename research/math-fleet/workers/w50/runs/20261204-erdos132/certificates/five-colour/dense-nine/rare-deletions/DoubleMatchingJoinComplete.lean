module
prelude
public import DoubleMatchingJoinGroup0
public import DoubleMatchingJoinGroup1
public import DoubleMatchingJoinGroup2
public import DoubleMatchingJoinGroup3
public import DoubleMatchingJoinGroup4
public import DoubleMatchingJoinGroup5
public import DoubleMatchingJoinGroup6
public import DoubleMatchingJoinGroup7
public import DoubleMatchingJoinGroup8
public section
namespace Erdos132.DoubleMatchingJoin
set_option maxHeartbeats 0
set_option maxRecDepth 30000
@[expose] def models : List Model := [model5359h3,model5360h3,model5363h3,model5364h3,model5370h3,model5371h3,model5373h3,model5375h1,model5377h2,model5378h3,model5391h3,model5392h3,model5394h1,model5394h3,model5396h3,model5400h1,model5407h2,model5420h3,model5425h0,model5432h0,model5434h0,model5437h0,model5438h0,model5445h3,model5448h1,model5453h3,model5454h0,model5460h2,model5461h1,model5462h3,model5463h0,model5466h0,model5467h0,model5468h0]
private theorem every : models.all check = true := by
  unfold models
  simp only [List.all_cons,List.all_nil,model5359h3_checked,model5360h3_checked,model5363h3_checked,model5364h3_checked,model5370h3_checked,model5371h3_checked,model5373h3_checked,model5375h1_checked,model5377h2_checked,model5378h3_checked,model5391h3_checked,model5392h3_checked,model5394h1_checked,model5394h3_checked,model5396h3_checked,model5400h1_checked,model5407h2_checked,model5420h3_checked,model5425h0_checked,model5432h0_checked,model5434h0_checked,model5437h0_checked,model5438h0_checked,model5445h3_checked,model5448h1_checked,model5453h3_checked,model5454h0_checked,model5460h2_checked,model5461h1_checked,model5462h3_checked,model5463h0_checked,model5466h0_checked,model5467h0_checked,model5468h0_checked,Bool.true_and]

/-- None of the 108 surviving triangles among the 530 allowed row-pair colours
reaches multiplicity ten in all three ordinary colours. -/
theorem no_balanced_double_matching (s : Model) (hs : s∈models) (p q r : Link)
    (hp : p∈s.links) (hq : q∈s.links) (hr : r∈s.links)
    (same : p.x=q.x) (left : p.y=r.x) (right : q.y=r.y) : lacks_ten s p q r :=
  small_colour s (List.all_eq_true.mp every s hs) p q r hp hq hr same left right
end Erdos132.DoubleMatchingJoin
#print axioms Erdos132.DoubleMatchingJoin.no_balanced_double_matching
