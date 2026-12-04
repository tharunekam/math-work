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
