import Tail139

/-! In the sparse right half, the last singleton red band cannot move to the right relative to the previous band. -/

namespace Green17Tight139
open Green17Prefix204

private theorem single_forbids (f : Nat → Bool) (s w : Nat) (one : count f s w=1)
    (x y : Nat) (start : s≤x) (ordered : x<y) (stop : y<s+w)
    (redx : f x=true) (redy : f y=true) : False := by
  have nd : [x,y].Nodup := by simp;omega
  have pts : ∀ k ∈ [x,y], s≤k ∧ k<s+w ∧ f k=true := by
    intro k mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq | eq <;> subst k <;> exact ⟨by omega,by omega,by assumption⟩
  have low := Green17Prefix138.count_of_original_points f s w [x,y] nd pts
  change 2≤count f s w at low
  omega

theorem right_order (f : Nat → Bool) (m : Original278 f) (low : count f 139 139≤10)
    (i j : Nat) (ij : i<j) (inside : j<14) (p : f (244+i)=true) (q : f (261+j)=true) : False := by
  let g := fun t => f (139+t)
  have cap : count g 0 139≤10 := by simpa [g,translated_count] using low
  have bands := edge_bands g (of_original g (restrict f m 139 (by decide)) cap) 0 (by decide)
  have prev : count f 241 17=1 := by simpa [g,translated_count] using bands.2.2.1
  have last : count f 258 17=1 := by simpa [g,translated_count] using bands.2.2.2
  obtain ⟨t,ht,bit⟩ := m.hit (245+i) 1 (by decide) (by omega)
  have red : f (245+i+t)=true := by simpa using bit
  by_cases lo : 245+i+t<258
  · exact single_forbids f 241 17 prev (244+i) (245+i+t) (by omega) (by omega) (by omega) p red
  · exact single_forbids f 258 17 last (245+i+t) (261+j) (by omega) (by omega) (by omega) red q

theorem tail_order_excluded (f : Nat → Bool) (m : Original278 f) (cap : count f 0 278≤21)
    (b x i j : Nat) (hb : Borders b) (hx : x<3) (ij : i<j) (lim : j<14)
    (marker : f (b+x)=true) (p : f (244+i)=true) (q : f (261+j)=true) : False := by
  by_cases low : count f 139 139≤10
  · exact right_order f m low i j ij lim p q
  · have split := count_join f 0 139 139
    change count f 0 278=count f 0 139+count f 139 139 at split
    have blue := (empty_half f m 0 (by decide) (by omega)) b hb x hx
    simp [marker] at blue

theorem unique_tail (f : Nat → Bool) (thin : ThinTail f) :
    ∃ k : Nat, 261≤k ∧ k≤274 ∧ f k=true ∧
      ∀ j : Nat, 261≤j → j≤275 → f j=true → j=k := by
  let xs := (List.range 14).filter (fun t => f (261+t))
  have len : xs.length=1 := by simpa [xs,Green17Prefix138.count_filter] using thin.1
  obtain ⟨t,eq⟩ := List.length_eq_one_iff.mp len
  have member : t∈xs := by rw [eq];simp
  have red := List.mem_filter.mp member
  have limit := List.mem_range.mp red.1
  refine ⟨261+t,by omega,by omega,red.2,?_⟩
  intro j lo hi bit
  have endBlue := thin.2
  have lt : j<275 := by
    by_cases h : j=275
    · subst j
      rw [endBlue] at bit
      contradiction
    · omega
  have color : f (261+(j-261))=true := by rwa [show 261+(j-261)=j by omega]
  have jm : j-261∈xs := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),color⟩
  rw [eq] at jm
  have same := List.mem_singleton.mp jm
  omega

#print axioms unique_tail
#print axioms right_order
#print axioms tail_order_excluded
end Green17Tight139
