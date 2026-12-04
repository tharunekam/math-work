import Compact33

/-! A cut tree may choose any board cell in its target mask. This supports
lifted masks outside the nine-by-nine region of the older corner decoder. -/
namespace Packing33Pilot
open Std.Sat Rup

abbrev PointTree := Nat → CellId × Nat

/-- The two horizontal arms or the two vertical arms can share a line.
Otherwise any intersection is one horizontal arm crossing one vertical arm. -/
def armOverlap (s t : Slot) : Prop :=
  let sr := s.1.val
  let sc := s.2.1.val
  let tr := t.1.val
  let tc := t.2.1.val
  let sh := sr+2*s.2.2.1.val
  let sv := sc+2*s.2.2.2.val
  let th := tr+2*t.2.2.1.val
  let tv := tc+2*t.2.2.2.val
  (sh = th ∧ sc ≤ tc+2 ∧ tc ≤ sc+2) ∨
  (sv = tv ∧ sr ≤ tr+2 ∧ tr ≤ sr+2) ∨
  (tr ≤ sh ∧ sh < tr+3 ∧ sc ≤ tv ∧ tv < sc+3) ∨
  (sr ≤ th ∧ th < sr+3 ∧ tc ≤ sv ∧ sv < tc+3)

instance (s t : Slot) : Decidable (armOverlap s t) := by
  unfold armOverlap
  infer_instance

theorem armOverlap_iff (s t : Slot) :
    armOverlap s t ↔ ¬ Disjoint (slotShape s) (slotShape t) := by
  rcases s with ⟨sr,sc,sa,sb⟩
  rcases t with ⟨tr,tc,ta,tb⟩
  have hsa := sa.isLt
  have hsb := sb.isLt
  have hta := ta.isLt
  have htb := tb.isLt
  let sm := fun u v => @mem_shape sr.val sc.val sa.val sb.val u v (by omega) (by omega)
  let tm := fun u v => @mem_shape tr.val tc.val ta.val tb.val u v (by omega) (by omega)
  rw [Finset.not_disjoint_iff]
  dsimp only [armOverlap,slotShape]
  constructor
  · intro intersects
    rcases intersects with hh | vv | hv | vh
    · obtain ⟨eq,left,right⟩ := hh
      by_cases le : sc.val ≤ tc.val
      · exact ⟨(sr.val+2*sa.val,tc.val),(sm _ _).mpr (by omega),(tm _ _).mpr (by omega)⟩
      · exact ⟨(sr.val+2*sa.val,sc.val),(sm _ _).mpr (by omega),(tm _ _).mpr (by omega)⟩
    · obtain ⟨eq,left,right⟩ := vv
      by_cases le : sr.val ≤ tr.val
      · exact ⟨(tr.val,sc.val+2*sb.val),(sm _ _).mpr (by omega),(tm _ _).mpr (by omega)⟩
      · exact ⟨(sr.val,sc.val+2*sb.val),(sm _ _).mpr (by omega),(tm _ _).mpr (by omega)⟩
    · obtain ⟨left,right,above,below⟩ := hv
      exact ⟨(sr.val+2*sa.val,tc.val+2*tb.val),(sm _ _).mpr (by omega),(tm _ _).mpr (by omega)⟩
    · obtain ⟨left,right,above,below⟩ := vh
      exact ⟨(tr.val+2*ta.val,sc.val+2*sb.val),(sm _ _).mpr (by omega),(tm _ _).mpr (by omega)⟩
  · rintro ⟨⟨u,v⟩,insideS,insideT⟩
    obtain ⟨sr0,sr1,sc0,sc1,armS⟩ := (sm u v).mp insideS
    obtain ⟨tr0,tr1,tc0,tc1,armT⟩ := (tm u v).mp insideT
    rcases armS with sh | sv <;> rcases armT with th | tv
    · exact Or.inl ⟨by omega,by omega,by omega⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega⟩))
    · exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)

def armClash (s t : Slot) : Bool := decide (s≠t ∧ armOverlap s t)

theorem armClash_off {x : Slot → Bool} (comp : compatible x) {s t : Slot}
    (hs : x s = true) (ht : x t = true) : armClash s t = false := by
  unfold armClash
  apply decide_eq_false
  rintro ⟨ne,overlap⟩
  exact (armOverlap_iff s t).mp overlap (comp (by simpa [active] using hs)
    (by simpa [active] using ht) ne)

def pointChoices (p : CellId) (placed : List Slot) : List Slot :=
  (slotsAt p).filter fun t => !(placed.any fun s => armClash s t)

theorem pointChoices_mem {x : Slot → Bool} (comp : compatible x) {placed : List Slot}
    (hs : ∀ s∈placed,x s = true) {p : CellId} (coveredP : pointOf p ∉ selectedHoles x) :
    ∃ t ∈ pointChoices p placed, x t = true := by
  have coverP : pointOf p ∈ selectedCover x := by
    by_contra h
    exact coveredP (Finset.mem_sdiff.mpr ⟨point_inside p,h⟩)
  obtain ⟨t,ton,ht⟩ := Finset.mem_biUnion.mp coverP
  have yes : x t = true := by simpa [active] using ton
  refine ⟨t,?_,yes⟩
  unfold pointChoices
  apply List.mem_filter.mpr
  refine ⟨(slotsAt_iff t p).mpr ht,?_⟩
  have none : (placed.any fun s => armClash s t)  =  false := by
    apply List.any_eq_false.mpr
    intro s member
    simp [armClash_off comp (hs s member) yes]
  simp [none]

def pointCheck (target : List CellId) (tree : PointTree) : Nat → Nat → List Slot → Bool
  | 0, _, _ => false
  | fuel+1, i, placed =>
    let row := tree i
    decide (row.1 ∈ target) &&
      ((pointChoices row.1 placed).zipIdx.all fun pair =>
        pointCheck target tree fuel (row.2+pair.2) (pair.1::placed))

theorem pointCheck_sound (target : List CellId) (tree : PointTree)
    (fuel i : Nat) (placed : List Slot) {x : Slot → Bool} (comp : compatible x)
    (activePlaced : ∀ s∈placed, x s=true)
    (coveredTarget : ∀ p∈target, pointOf p ∉ selectedHoles x)
    (checked : pointCheck target tree fuel i placed=true) : False := by
  induction fuel generalizing i placed with
  | zero => simp [pointCheck] at checked
  | succ k ih =>
    obtain ⟨member,children⟩ := Bool.and_eq_true_iff.mp checked
    let row := tree i
    have inside : row.1 ∈ target := of_decide_eq_true member
    obtain ⟨t,ht,on⟩ := pointChoices_mem comp activePlaced (coveredTarget row.1 inside)
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ht
    have pair : (t,j) ∈ (pointChoices row.1 placed).zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr hj
    have good := List.all_eq_true.mp children (t,j) pair
    apply ih (row.2+j) (t::placed) _ good
    intro s hs
    rcases List.mem_cons.mp hs with rfl | before
    · exact on
    · exact activePlaced s before

theorem pointCut_physical (target : List CellId) (tree : PointTree) (fuel root : Nat)
    (checked : pointCheck target tree fuel root []=true) (x : Slot → Bool) (comp : compatible x) :
    (cutClause target).eval (valuation x)=true := by
  by_contra fail
  apply pointCheck_sound target tree fuel root [] comp (by simp) _ checked
  intro p hp hole
  apply fail
  apply List.any_eq_true.mpr
  exact ⟨(.hole p,true),List.mem_map.mpr ⟨p,hp,rfl⟩,by simp [valuation,hole]⟩

end Packing33Pilot

namespace Packing33Pilot
private def target3 : List CellId := [957,959,991,993,1023,1024,1025,1027,1056,1057,1059]
private def nodes3 : Array (Nat × Nat) := #[(1056,1),(1024,4),(1024,5),(1023,8),(1057,9),(957,9),(957,10),(991,11),(991,12),(1025,12),(1059,13),(959,14),(993,14),(1027,14),(993,16),(959,16),(993,17)]
private def tree3 : PointTree := fun i =>
  let row := (nodes3[i]?).getD (0,0)
  (cellOfCode row.1,row.2)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem pointCutControl3 : pointCheck target3 tree3 7 0 [] = true := by
  decide +kernel

private def target30 : List CellId := [759,760,761,792,794,795,799,827,830,831,858,859,860,863,866,891,892,894,898,928,957,958,961,962,990,992,993,996,1024,1027,1028,1030,1056,1057,1059,1062]
private def nodes30 : Array (Nat × Nat) := #[(1056,1),(1024,4),(1024,5),(1024,8),(1057,9),(957,9),(957,10),(1059,11),(990,12),(992,13),(1059,15),(1027,16),(891,17),(1059,20),(1059,21),(1027,21),(992,23),(892,25),(1059,26),(858,29),(1027,30),(992,30),(992,30),(957,31),(957,31),(859,32),(1027,32),(1027,33),(993,36),(859,36),(993,36),(958,36),(961,36),(1028,37),(1062,38),(1062,39),(962,40),(996,40),(1030,40),(1030,42),(996,43),(996,43),(961,45),(962,47),(962,47),(962,50),(962,51),(928,51),(928,51),(859,53),(792,56),(894,60),(894,60),(792,63),(792,64),(894,65),(760,66),(859,70),(759,72),(859,73),(859,73),(859,73),(792,74),(760,77),(894,78),(827,79),(827,81),(859,85),(794,87),(859,88),(827,89),(827,89),(760,91),(827,91),(760,91),(827,95),(759,97),(860,98),(760,99),(792,101),(792,101),(794,102),(859,103),(859,103),(859,103),(794,103),(827,103),(859,104),(761,104),(760,106),(795,107),(794,109),(794,110),(794,111),(794,111),(760,112),(795,113),(760,115),(827,115),(827,115),(794,116),(760,116),(860,116),(794,116),(794,116),(794,117),(761,117),(760,117),(760,117),(827,118),(827,118),(761,118),(761,118),(760,118),(760,118),(794,119),(863,119),(761,122),(761,122),(831,122),(898,124),(830,125),(898,126),(898,127),(866,127),(831,129),(866,129),(831,129),(831,129),(799,130)]
private def tree30 : PointTree := fun i =>
  let row := (nodes30[i]?).getD (0,0)
  (cellOfCode row.1,row.2)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem pointCutControl30 : pointCheck target30 tree30 20 0 [] = true := by
  decide +kernel

end Packing33Pilot
