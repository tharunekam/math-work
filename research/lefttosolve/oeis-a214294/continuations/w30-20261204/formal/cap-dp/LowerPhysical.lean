import InterfaceProjection

/-! Restrict the original family by physical anchor row and half, then use the
same registered column-group machinery in a chart on the residual strip. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerTransfer

def absCol (rev : Bool) (c : Nat) : Nat := if rev then 32-c else c
def absAnchor (rev : Bool) (j : Nat) : Nat := if rev then 30-j else j
def absArm (rev : Bool) (b : Nat) : Nat := if rev then 1-b else b
def world (k : Nat) (rev : Bool) (p : Cell) : Cell := (k+p.1,absCol rev p.2)

theorem absCol_twice (rev : Bool) {c : Nat} (hc : c < 33) :
    absCol rev (absCol rev c) = c := by
  cases rev
  · rfl
  · change 32-(32-c)=c
    omega

theorem world_inj {k : Nat} {rev : Bool} {p q : Cell}
    (hp : p.2 < 33) (hq : q.2 < 33) (eq : world k rev p = world k rev q) : p = q := by
  obtain ⟨r,c⟩ := p
  obtain ⟨u,d⟩ := q
  apply Prod.ext
  · have e : k+r=k+u := congrArg Prod.fst eq
    change r=u
    omega
  · have e : absCol rev c=absCol rev d := congrArg Prod.snd eq
    exact (absCol_twice rev hp).symm.trans ((congrArg (absCol rev) e).trans (absCol_twice rev hq))

theorem shape_image (k : Nat) (rev : Bool) (i j a b : Nat) (hj : j+3 ≤ 33)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    (vCells i j a b).image (world k rev) =
      vCells (k+i) (absAnchor rev j) a (absArm rev b) := by
  have hab : absArm rev b ≤ 1 := by
    cases rev
    · exact hb
    · exact Nat.sub_le _ _
  ext p
  obtain ⟨r,c⟩ := p
  constructor
  · intro hp
    obtain ⟨⟨u,v⟩,hit,eq⟩ := Finset.mem_image.mp hp
    have bounds := (mem_shape ha hb).mp hit
    have e₁ : k+u=r := congrArg Prod.fst eq
    have e₂ : absCol rev v=c := congrArg Prod.snd eq
    rw [←e₁,←e₂]
    apply (mem_shape ha hab).mpr
    cases rev
    · change k+i ≤ k+u ∧ k+u < k+i+3 ∧ j ≤ v ∧ v < j+3 ∧ (k+u=k+i+2*a ∨ v=j+2*b)
      omega
    · change k+i ≤ k+u ∧ k+u < k+i+3 ∧ 30-j ≤ 32-v ∧ 32-v < 30-j+3 ∧
        (k+u=k+i+2*a ∨ 32-v=30-j+2*(1-b))
      omega
  · intro hp
    have bounds := (mem_shape ha hab).mp hp
    refine Finset.mem_image.mpr ⟨(r-k,absCol rev c),(mem_shape ha hb).mpr ?_,?_⟩
    · cases rev <;> simp_all [absCol,absAnchor,absArm] <;> omega
    · cases rev <;> simp_all [world,absCol,absAnchor,absArm,Prod.mk.injEq] <;> omega

def belongs (F : Family) (k w : Nat) (rev : Bool) (t : Slot) : Prop :=
  k+t.1.val < 31 ∧ t.2.1.val < w ∧ (slotShape t).image (world k rev) ∈ F

instance (F : Family) (k w : Nat) (rev : Bool) (t : Slot) :
    Decidable (belongs F k w rev t) := by unfold belongs; infer_instance

def chart (F : Family) (k w : Nat) (rev : Bool) : Family :=
  ((Finset.univ : Finset Slot).filter (belongs F k w rev)).image slotShape

theorem mem_chart (F : Family) (k w : Nat) (rev : Bool) (s : Tile) :
    s ∈ chart F k w rev ↔ ∃ t : Slot, belongs F k w rev t ∧ slotShape t = s := by
  simp [chart]

theorem chart_tile_image {F : Family} {k w : Nat} {rev : Bool} {s : Tile}
    (hs : s ∈ chart F k w rev) : s.image (world k rev) ∈ F := by
  obtain ⟨t,h,rfl⟩ := (mem_chart ..).mp hs
  exact h.2.2

theorem legal_col {s : Tile} (hs : s ∈ placements 33) {p : Cell} (hp : p ∈ s) : p.2 < 33 := by
  obtain ⟨i,j,a,b,_,hj,ha,hb,rfl⟩ := hs
  obtain ⟨r,c⟩ := p
  have h := (mem_shape ha hb).mp hp
  change c < 33
  omega

theorem chart_legal {F : Family} {k w : Nat} {rev : Bool} {s : Tile}
    (hs : s ∈ chart F k w rev) : s ∈ placements 33 := by
  obtain ⟨t,_,rfl⟩ := (mem_chart ..).mp hs
  exact slot_legal t

theorem mem_image_world {s : Tile} (hs : s ∈ placements 33) {k : Nat} {rev : Bool}
    {p : Cell} (hp : p.2 < 33) : world k rev p ∈ s.image (world k rev) ↔ p ∈ s := by
  constructor
  · intro h
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp h
    exact world_inj (legal_col hs hq) hp eq ▸ hq
  · intro h
    exact Finset.mem_image.mpr ⟨p,h,rfl⟩

theorem chart_packing {F : Family} (valid : IsPacking 33 F) (k w : Nat) (rev : Bool) :
    IsPacking 33 (chart F k w rev) := by
  constructor
  · intro s hs
    exact chart_legal hs
  · intro s hs t ht ne
    have diff : s.image (world k rev) ≠ t.image (world k rev) := by
      intro eq
      apply ne
      ext p
      constructor
      · intro hit
        apply (mem_image_world (k:=k) (rev:=rev) (chart_legal ht) (legal_col (chart_legal hs) hit)).mp
        rw [←eq]
        exact Finset.mem_image.mpr ⟨_,hit,rfl⟩
      · intro hit
        apply (mem_image_world (k:=k) (rev:=rev) (chart_legal hs) (legal_col (chart_legal ht) hit)).mp
        rw [eq]
        exact Finset.mem_image.mpr ⟨_,hit,rfl⟩
    apply Finset.disjoint_left.mpr
    intro p ps pt
    exact Finset.disjoint_left.mp
      (valid.2 (chart_tile_image hs) (chart_tile_image ht) diff)
      (Finset.mem_image.mpr ⟨p,ps,rfl⟩) (Finset.mem_image.mpr ⟨p,pt,rfl⟩)

theorem shape_in_upper {F : Family} {k i j a b : Nat}
    (hi : i < k) (hj : j+3 ≤ 33) (ha : a ≤ 1) (hb : b ≤ 1)
    (hs : vCells i j a b ∈ F) : vCells i j a b ⊆ upperCovered F k := by
  intro p hp
  let v := decide (a=1)
  let z := decide (b=1)
  have bit (n : Nat) (hn : n ≤ 1) : bitValue (decide (n=1)) = n := by
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;> decide
  have eq : stamp j (tile i v z) = vCells i j a b := by
    rw [stamp_tile,bit a ha,bit b hb]
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_range.mpr (by omega),?_⟩
  exact (mem_poolCover ..).mpr ⟨_,legal_tile_in_column k 33 i j v z hi hj,eq.symm ▸ hs,eq.symm ▸ hp⟩

theorem upper_subset (F : Family) (k : Nat) : upperCovered F k ⊆ covered F := by
  intro p hp
  obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨g,_,ht,pt⟩ := (mem_poolCover ..).mp hit
  exact Finset.mem_biUnion.mpr ⟨_,ht,pt⟩

theorem chart_tile {F : Family} {k w i j a b : Nat} {rev : Bool}
    (hi : k+i < 31) (hj : j < 31) (hw : j < w) (ha : a ≤ 1) (hb : b ≤ 1)
    (hF : vCells (k+i) (absAnchor rev j) a (absArm rev b) ∈ F) :
    vCells i j a b ∈ chart F k w rev := by
  let t : Slot := (⟨i,by omega⟩,⟨j,hj⟩,⟨a,by omega⟩,⟨b,by omega⟩)
  apply (mem_chart ..).mpr
  refine ⟨t,⟨hi,hw,?_⟩,rfl⟩
  change (vCells i j a b).image (world k rev) ∈ F
  rwa [shape_image k rev i j a b (by omega) ha hb]

theorem chart_covered_image {F : Family} {k w : Nat} {rev : Bool} {p : Cell}
    (h : p ∈ covered (chart F k w rev)) : world k rev p ∈ covered F := by
  obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨_,chart_tile_image hs,Finset.mem_image.mpr ⟨_,hp,rfl⟩⟩

theorem actual_chart_disjoint {F : Family} (valid : IsPacking 33 F) {k w : Nat}
    {rev : Bool} {r c : Nat} (h : (r,c) ∈ covered (chart F k w rev)) :
    world k rev (r,c) ∉ upperCovered F k := by
  obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp h
  obtain ⟨t,chosen,rfl⟩ := (mem_chart ..).mp hs
  have hi := chosen.1
  have tileF := chosen.2.2
  have origin := shape_image k rev t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val
    (by omega) (by omega) (by omega)
  change (vCells _ _ _ _).image (world k rev) ∈ F at tileF
  rw [origin] at tileF
  have ha : t.2.2.1.val ≤ 1 := by omega
  have hb : absArm rev t.2.2.2.val ≤ 1 := by
    cases rev
    · exact Nat.le_of_lt_succ t.2.2.2.isLt
    · exact Nat.sub_le _ _
  have disj := lower_tile_disjoint valid ha hb (show k ≤ k+t.1.val by omega) tileF
  apply Finset.disjoint_left.mp disj
  rw [←origin]
  exact Finset.mem_image.mpr ⟨_,hp,rfl⟩

/-- Exact physical partition of a row at or below the cut. The two relative
column coordinates run from opposite outer edges toward the seam. -/
theorem registered_split {F : Family} (valid : IsPacking 33 F) (k r c : Nat) (hc : c < 33) :
    (k+r,c) ∈ covered F ↔ k+r ∈ actualMask F k c ∨
      (r,c) ∈ covered (chart F k 16 false) ∨
      (r,32-c) ∈ covered (chart F k 15 true) := by
  constructor
  · intro hit
    obtain ⟨s,hs,point⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := valid.1 s hs
    by_cases top : i < k
    · exact Or.inl ((mem_actualMask ..).mpr ⟨shape_in_upper top hj ha hb hs point,by omega⟩)
    have roweq : k+(i-k)=i := by omega
    by_cases left : j < 16
    · right
      left
      have chosen : vCells (i-k) j a b ∈ chart F k 16 false := by
        apply chart_tile (by omega) (by omega) left ha hb
        simpa only [absAnchor,absArm,Bool.false_eq_true,↓reduceIte,roweq] using hs
      apply Finset.mem_biUnion.mpr
      refine ⟨_,chosen,(mem_shape ha hb).mpr ?_⟩
      have bds := (mem_shape ha hb).mp point
      omega
    · right
      right
      have hb' : 1-b ≤ 1 := by omega
      have chosen : vCells (i-k) (30-j) a (1-b) ∈ chart F k 15 true := by
        apply chart_tile (by omega) (by omega) (by omega) ha hb'
        simpa only [absAnchor,absArm,↓reduceIte,roweq,show 30-(30-j)=j by omega,
          show 1-(1-b)=b by omega] using hs
      apply Finset.mem_biUnion.mpr
      refine ⟨_,chosen,(mem_shape ha hb').mpr ?_⟩
      have bds := (mem_shape ha hb).mp point
      omega
  · rintro (top | left | right)
    · exact upper_subset F k ((mem_actualMask ..).mp top).1
    · exact chart_covered_image left
    · have h := chart_covered_image right
      simpa only [world,absCol,↓reduceIte,show 32-(32-c)=c by omega] using h

end CapDP.LowerPhysical
