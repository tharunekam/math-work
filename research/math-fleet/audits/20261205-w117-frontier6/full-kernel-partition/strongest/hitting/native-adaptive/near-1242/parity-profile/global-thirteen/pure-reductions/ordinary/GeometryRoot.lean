import PatternM2047
import PatternM3071
import PatternM3583
import PatternM3839
import PatternM3967
import PatternM4031
import PatternM4063
import PatternM4079
import PatternM4087
import PatternM4091
import PatternM4093
import PatternM4094
import PatternM5119
import PatternM5631
import PatternM5887
import PatternM6015
import PatternM6079
import PatternM6111
import PatternM6127
import PatternM6135
import PatternM6139
import PatternM6141
import PatternM6142
import PatternM6655
import PatternM6911
import PatternM7039
import PatternM7103
import PatternM7135
import PatternM7151
import PatternM7159
import PatternM7163
import PatternM7165
import PatternM7166
import PatternM7423
import PatternM7551
import PatternM7615
import PatternM7647
import PatternM7663
import PatternM7671
import PatternM7675
import PatternM7677
import PatternM7678
import PatternR574
import PatternM7903
import PatternM7919
import PatternM7927
import PatternM7931
import PatternM7933
import PatternM7934
import PatternM8031
import PatternM8047
import PatternM8055
import PatternM8059
import PatternM8061
import PatternM8062
import PatternM8095
import PatternM8111
import PatternM8119
import PatternM8123
import PatternM8125
import PatternM8126
import PatternM8143
import PatternM8151
import PatternM8155
import PatternM8157
import PatternM8158
import PatternM8167
import PatternM8171
import PatternM8173
import PatternM8174
import PatternM8179
import PatternM8181
import PatternM8182
import PatternM8185
import PatternM8186
import PatternM8188
import GeometryCapacity

namespace Green17Marked243

set_option maxHeartbeats 150000000
set_option maxRecDepth 200000

theorem pure {f : Nat → Bool} (hr : GreenAP243.NoTriple f) (hb : GreenAP243.HasEdges f) :
    (marks.filter (fun x => f x = true)).card ≤ 10 := by
  apply capacity
  intro g hg
  simp only [masks, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Green17Patterns.M2047.excluded f hr hb
  · exact Green17Patterns.M3071.excluded f hr hb
  · exact Green17Patterns.M3583.excluded f hr hb
  · exact Green17Patterns.M3839.excluded f hr hb
  · exact Green17Patterns.M3967.excluded f hr hb
  · exact Green17Patterns.M4031.excluded f hr hb
  · exact Green17Patterns.M4063.excluded f hr hb
  · exact Green17Patterns.M4079.excluded f hr hb
  · exact Green17Patterns.M4087.excluded f hr hb
  · exact Green17Patterns.M4091.excluded f hr hb
  · exact Green17Patterns.M4093.excluded f hr hb
  · exact Green17Patterns.M4094.excluded f hr hb
  · exact Green17Patterns.M5119.excluded f hr hb
  · exact Green17Patterns.M5631.excluded f hr hb
  · exact Green17Patterns.M5887.excluded f hr hb
  · exact Green17Patterns.M6015.excluded f hr hb
  · exact Green17Patterns.M6079.excluded f hr hb
  · exact Green17Patterns.M6111.excluded f hr hb
  · exact Green17Patterns.M6127.excluded f hr hb
  · exact Green17Patterns.M6135.excluded f hr hb
  · exact Green17Patterns.M6139.excluded f hr hb
  · exact Green17Patterns.M6141.excluded f hr hb
  · exact Green17Patterns.M6142.excluded f hr hb
  · exact Green17Patterns.M6655.excluded f hr hb
  · exact Green17Patterns.M6911.excluded f hr hb
  · exact Green17Patterns.M7039.excluded f hr hb
  · exact Green17Patterns.M7103.excluded f hr hb
  · exact Green17Patterns.M7135.excluded f hr hb
  · exact Green17Patterns.M7151.excluded f hr hb
  · exact Green17Patterns.M7159.excluded f hr hb
  · exact Green17Patterns.M7163.excluded f hr hb
  · exact Green17Patterns.M7165.excluded f hr hb
  · exact Green17Patterns.M7166.excluded f hr hb
  · exact Green17Patterns.M7423.excluded f hr hb
  · exact Green17Patterns.M7551.excluded f hr hb
  · exact Green17Patterns.M7615.excluded f hr hb
  · exact Green17Patterns.M7647.excluded f hr hb
  · exact Green17Patterns.M7663.excluded f hr hb
  · exact Green17Patterns.M7671.excluded f hr hb
  · exact Green17Patterns.M7675.excluded f hr hb
  · exact Green17Patterns.M7677.excluded f hr hb
  · exact Green17Patterns.M7678.excluded f hr hb
  · intro h
    apply Green17Patterns.R574.excluded f hr hb
    intro y hy
    have incl : Green17Patterns.R574.cells.toFinset ⊆ ([0,18,34,44,76,80,102,158,180,210,242] : List Nat).toFinset := by decide +kernel
    exact h y (List.mem_toFinset.mp (incl (List.mem_toFinset.mpr hy)))
  · intro h
    apply Green17Patterns.R574.excluded f hr hb
    intro y hy
    have incl : Green17Patterns.R574.cells.toFinset ⊆ ([0,18,34,44,76,80,120,158,180,210,242] : List Nat).toFinset := by decide +kernel
    exact h y (List.mem_toFinset.mp (incl (List.mem_toFinset.mpr hy)))
  · exact Green17Patterns.M7903.excluded f hr hb
  · exact Green17Patterns.M7919.excluded f hr hb
  · exact Green17Patterns.M7927.excluded f hr hb
  · exact Green17Patterns.M7931.excluded f hr hb
  · exact Green17Patterns.M7933.excluded f hr hb
  · exact Green17Patterns.M7934.excluded f hr hb
  · intro h
    apply Green17Patterns.R574.excluded f hr hb
    intro y hy
    have incl : Green17Patterns.R574.cells.toFinset ⊆ ([0,18,34,44,76,80,154,158,180,210,242] : List Nat).toFinset := by decide +kernel
    exact h y (List.mem_toFinset.mp (incl (List.mem_toFinset.mpr hy)))
  · exact Green17Patterns.M8031.excluded f hr hb
  · exact Green17Patterns.M8047.excluded f hr hb
  · exact Green17Patterns.M8055.excluded f hr hb
  · exact Green17Patterns.M8059.excluded f hr hb
  · exact Green17Patterns.M8061.excluded f hr hb
  · exact Green17Patterns.M8062.excluded f hr hb
  · exact Green17Patterns.M8095.excluded f hr hb
  · exact Green17Patterns.M8111.excluded f hr hb
  · exact Green17Patterns.M8119.excluded f hr hb
  · exact Green17Patterns.M8123.excluded f hr hb
  · exact Green17Patterns.M8125.excluded f hr hb
  · exact Green17Patterns.M8126.excluded f hr hb
  · exact Green17Patterns.M8143.excluded f hr hb
  · exact Green17Patterns.M8151.excluded f hr hb
  · exact Green17Patterns.M8155.excluded f hr hb
  · exact Green17Patterns.M8157.excluded f hr hb
  · exact Green17Patterns.M8158.excluded f hr hb
  · exact Green17Patterns.M8167.excluded f hr hb
  · exact Green17Patterns.M8171.excluded f hr hb
  · exact Green17Patterns.M8173.excluded f hr hb
  · exact Green17Patterns.M8174.excluded f hr hb
  · exact Green17Patterns.M8179.excluded f hr hb
  · exact Green17Patterns.M8181.excluded f hr hb
  · exact Green17Patterns.M8182.excluded f hr hb
  · exact Green17Patterns.M8185.excluded f hr hb
  · exact Green17Patterns.M8186.excluded f hr hb
  · exact Green17Patterns.M8188.excluded f hr hb

theorem original_forward {f : Nat → Bool} (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {b : Nat} (hb : b ≤ 35) : (marks.filter (fun x => f (b+x) = true)).card ≤ 10 := by
  have hs := GreenAPWindow243.model_APs f hf
  have h := pure (GreenAPWindow243.forward_red hb hs.1) (GreenAPWindow243.forward_blue hb hs.2)
  have e : marks.filter (fun x => GreenAPWindow243.forward f b x = true) =
      marks.filter (fun x => f (b+x) = true) := by
    apply Finset.filter_congr
    intro x hx
    simp only [GreenAPWindow243.forward, if_pos (mark_inside hx)]
  simpa only [e] using h

theorem original_backward {f : Nat → Bool} (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {b : Nat} (hb : b ≤ 35) : (marks.filter (fun x => f (b+(242-x)) = true)).card ≤ 10 := by
  have hs := GreenAPWindow243.model_APs f hf
  have h := pure (GreenAPWindow243.backward_red hb hs.1) (GreenAPWindow243.backward_blue hb hs.2)
  have e : marks.filter (fun x => GreenAPWindow243.backward f b x = true) =
      marks.filter (fun x => f (b+(242-x)) = true) := by
    apply Finset.filter_congr
    intro x hx
    simp only [GreenAPWindow243.backward, if_pos (mark_inside hx)]
  simpa only [e] using h

end Green17Marked243

#print axioms Green17Marked243.pure
#print axioms Green17Marked243.original_forward
#print axioms Green17Marked243.original_backward
