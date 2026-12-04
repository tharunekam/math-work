import InterfaceProjection
import BitFrontier
import RowGeometry
import IndexedImage
import WeightedLayout

set_option maxHeartbeats 150000


/-! Packed refinements of the physical minimum-hole half-strip transitions. -/
namespace CapDP.LowerBits
open CapDP.GeometryTransfer CapDP.BitTransfer
open CapDP.LowerTransfer
abbrev LG := CapDP.GeometryTransfer.Group
abbrev LR := Finset Nat

def allowed (s : Seam) (preAfter : LR) (g : LG) : Prop :=
  Compatible ⟨s.first,s.second,preAfter⟩ g
instance (s : Seam) (p : LR) (g : LG) : Decidable (allowed s p g) := by unfold allowed; infer_instance

def newState (s : Seam) (preAfter : LR) (g : LG) : Seam :=
  ⟨s.second ∪ g.middle,preAfter ∪ g.last⟩

def charge (s : Seam) (g : LG) : Nat := (Finset.range 17 \ (s.first ∪ g.first)).card

def physicalEdges (pool : List LG) (preAfter : LR) (s : Seam) : Layer Seam :=
  ((groups pool).filter (allowed s preAfter)).image fun g => (newState s preAfter g,charge s g)

def encodeState (s : Seam) : Carry := ⟨encode s.first,encode s.second⟩

theorem encodeState_inj : Function.Injective encodeState := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have ac : encode a=encode c := congrArg Carry.x eq
  have bd : encode b=encode d := congrArg Carry.y eq
  have eq₁ := encode_injective ac
  have eq₂ := encode_injective bd
  subst c
  subst d
  rfl

def stepBits (s : Carry) (p : Nat) (g : Bits) : Carry :=
  ⟨s.y ||| g.y,p ||| g.z⟩

def costBits (s : Carry) (g : Bits) : Nat :=
  ((Finset.range 17).filter fun r => (s.x ||| g.x).testBit r = false).card

theorem packed_state (s : Seam) (pre : LR) (g : LG) :
    stepBits (encodeState s) (encode pre) (pack g) = encodeState (newState s pre g) := by
  simp only [stepBits,encodeState,pack,newState,encode_or]

theorem packed_cost (s : Seam) (g : LG) : costBits (encodeState s) (pack g) = charge s g := by
  unfold costBits charge
  apply congrArg Finset.card
  ext r
  have bit := bit_encode (s.first ∪ g.first) r
  rw [encode_or] at bit
  change r ∈ (Finset.range 17).filter (fun i => (encode s.first ||| encode g.first).testBit i = false) ↔ _
  simp only [Finset.mem_filter,Finset.mem_sdiff]
  cases h : (encode s.first ||| encode g.first).testBit r <;> simp_all

def packedEdges (pool : List LG) (pre : Nat) (s : Carry) : List (Carry × Nat) :=
  ((enumerate pool).filter fun g => decide (Clear ⟨s.x,s.y,pre⟩ g)).map fun g =>
    (stepBits s pre g,costBits s g)

theorem packedEdges_spec (pool : List LG) (pre : LR) (s : Seam) (p : Carry × Nat) :
    p ∈ packedEdges pool (encode pre) (encodeState s) ↔
      ∃ e ∈ physicalEdges pool pre s, (encodeState e.1,e.2)=p := by
  constructor
  · intro hp
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hp
    obtain ⟨inPool,hclear⟩ := List.mem_filter.mp hb
    obtain ⟨g,hg,rfl⟩ := (enumerate_spec ..).mp inPool
    have fit : allowed s pre g := (pack_clear ⟨s.first,s.second,pre⟩ g).mp (of_decide_eq_true hclear)
    refine ⟨_,Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,fit⟩,rfl⟩,?_⟩
    simpa only [packed_state,packed_cost] using eq
  · rintro ⟨e,he,rfl⟩
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hg
    apply List.mem_map.mpr
    refine ⟨pack g,List.mem_filter.mpr ⟨(enumerate_spec ..).mpr ⟨g,hm,rfl⟩,?_⟩,?_⟩
    · exact decide_eq_true ((pack_clear ⟨s.first,s.second,pre⟩ g).mpr hc)
    · simp only [packed_state,packed_cost]

/-- A faster generator may replace the reference packed enumeration by
establishing this interface for its returned edges. -/
structure Stage where
  pool : List LG
  preAfter : LR
  edges : Carry → List (Carry × Nat)
  exact_edges : ∀ s p, p ∈ edges (encodeState s) ↔
    ∃ e ∈ physicalEdges pool preAfter s, (encodeState e.1,e.2)=p

def referenceStage (pool : List LG) (pre : LR) : Stage :=
  ⟨pool,pre,packedEdges pool (encode pre),packedEdges_spec pool pre⟩

def physicalStage (t : Stage) : Seam → Layer Seam := physicalEdges t.pool t.preAfter

abbrev Costed := Carry × Nat

def Represents (kept : List Costed) (raw : Layer Seam) : Prop :=
  (∀ p ∈ kept, ∃ q ∈ raw, encodeState q.1=p.1 ∧ q.2=p.2) ∧
  (∀ q ∈ raw, ∃ p ∈ kept, encodeState q.1=p.1 ∧ p.2≤q.2)

def expand (stage : Stage) (front : List Costed) : List Costed :=
  front.flatMap fun p => (stage.edges p.1).map fun e => (e.1,p.2+e.2)

theorem expansion_represents (stage : Stage) (front : List Costed) (raw : Layer Seam)
    (valid : Represents front raw) :
    Represents (expand stage front) (extend raw (physicalStage stage)) := by
  constructor
  · intro p hp
    obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    obtain ⟨u,hu,key,cost⟩ := valid.1 s hs
    rw [←key] at he
    obtain ⟨f,hf,eq⟩ := (stage.exact_edges u.1 e).mp he
    exact ⟨(f.1,u.2+f.2),Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨f,hf,rfl⟩⟩,
      congrArg Prod.fst eq,by rw [cost,show f.2=e.2 from congrArg Prod.snd eq]⟩
  · intro p hp
    obtain ⟨u,hu,hm⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨s,hs,key,cost⟩ := valid.2 u hu
    have hit : (encodeState e.1,e.2) ∈ stage.edges s.1 := by
      rw [←key]
      exact (stage.exact_edges _ _).mpr ⟨e,he,rfl⟩
    exact ⟨(encodeState e.1,s.2+e.2),List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨_,hit,rfl⟩⟩,
      rfl,Nat.add_le_add_right cost _⟩

def Compress (kept old : List Costed) : Prop :=
  (∀ z ∈ kept, z ∈ old) ∧ (∀ p ∈ old, ∃ q ∈ kept, q.1=p.1 ∧ q.2≤p.2)

theorem compress_refl (xs : List Costed) : Compress xs xs :=
  ⟨fun _ h => h,fun p h => ⟨p,h,rfl,le_rfl⟩⟩

theorem compress_comp {x y z : List Costed} (a : Compress x y) (b : Compress y z) : Compress x z := by
  constructor
  · exact fun k h => b.1 k (a.1 k h)
  · intro p hp
    obtain ⟨q,hq,qk,qc⟩ := b.2 p hp
    obtain ⟨u,hu,uk,uc⟩ := a.2 q hq
    exact ⟨u,hu,uk.trans qk,uc.trans qc⟩

theorem compress_same {x y : List Costed} (h : ∀ z, z∈x ↔ z∈y) : Compress x y :=
  ⟨fun z => (h z).mp,fun z hz => ⟨z,(h z).mpr hz,rfl,le_rfl⟩⟩

theorem compress_prepend {x y : List Costed} (pre : List Costed) (h : Compress x y) :
    Compress (pre++x) (pre++y) := by
  constructor
  · intro p hp
    exact List.mem_append.mpr ((List.mem_append.mp hp).imp_right (h.1 p))
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨p,List.mem_append.mpr (Or.inl hp),rfl,le_rfl⟩
    · obtain ⟨q,hq,k,c⟩ := h.2 p hp
      exact ⟨q,List.mem_append.mpr (Or.inr hq),k,c⟩

def pushMin (acc : List Costed) (p : Costed) : List Costed :=
  match acc with
  | [] => [p]
  | q::qs => if q.1=p.1 then (if q.2≤p.2 then q::qs else p::qs) else p::q::qs

theorem pushMin_compress (acc : List Costed) (p : Costed) : Compress (pushMin acc p) (p::acc) := by
  cases acc with
  | nil => exact compress_refl _
  | cons q qs =>
    by_cases key : q.1=p.1
    · by_cases cost : q.2≤p.2
      · simp only [pushMin,if_pos key,if_pos cost]
        constructor
        · exact fun _ h => List.mem_cons_of_mem _ h
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨q,List.mem_cons_self,key,cost⟩
          · exact ⟨z,hz,rfl,le_rfl⟩
      · simp only [pushMin,if_pos key,if_neg cost]
        constructor
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨_,List.mem_cons_self,rfl,le_rfl⟩
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact ⟨_,List.mem_cons_self,key.symm,by omega⟩
            · exact ⟨z,List.mem_cons_of_mem _ hz,rfl,le_rfl⟩
    · simp only [pushMin,if_neg key]
      exact compress_refl _

def optimize (xs : List Costed) : List Costed :=
  (xs.mergeSort (fun a b => CapDP.BitFrontier.smaller a.1 b.1)).foldl pushMin []

theorem fold_compress (xs acc : List Costed) : Compress (xs.foldl pushMin acc) (xs++acc) := by
  induction xs generalizing acc with
  | nil => exact compress_refl _
  | cons p ps ih =>
    apply compress_comp (ih (pushMin acc p))
    apply compress_comp (compress_prepend ps (pushMin_compress acc p))
    apply compress_same
    intro z
    simp only [List.mem_append,List.mem_cons]
    tauto

theorem optimized (xs : List Costed) : Compress (optimize xs) xs := by
  apply compress_comp (fold_compress _ [])
  apply compress_same
  intro z
  rw [List.append_nil]
  exact (List.mergeSort_perm ..).mem_iff

theorem represented_after_compression {kept old : List Costed} {raw : Layer Seam}
    (comp : Compress kept old) (valid : Represents old raw) : Represents kept raw := by
  constructor
  · exact fun z h => valid.1 z (comp.1 z h)
  · intro q hq
    obtain ⟨p,hp,k,c⟩ := valid.2 q hq
    obtain ⟨u,hu,uk,uc⟩ := comp.2 p hp
    exact ⟨u,hu,k.trans uk.symm,uc.trans c⟩

def sweep : List Stage → List Costed → List Costed
  | [], front => front
  | s::ss, front => sweep ss (optimize (expand s front))

theorem sweep_represents (stages : List Stage) (front : List Costed) (raw : Layer Seam)
    (valid : Represents front raw) :
    Represents (sweep stages front) (CapDP.LowerTransfer.run false (stages.map physicalStage) raw) := by
  induction stages generalizing front raw with
  | nil => exact valid
  | cons t ts ih =>
    exact ih _ _ (represented_after_compression (optimized _) (expansion_represents t _ _ valid))

def PackedJoin (base : Seam) (l r : Carry) : Prop :=
  (l.x &&& r.y)=encode base.first ∧ (l.y &&& r.x)=encode base.second

theorem packed_join_iff (base l r : Seam) :
    PackedJoin base (encodeState l) (encodeState r) ↔ Joinable base l r := by
  simp only [PackedJoin,encodeState,Joinable,←encode_and,encode_injective.eq_iff]

def missing (a b : Nat) : Nat := ((Finset.range 17).filter (fun r => (a ||| b).testBit r=false)).card

theorem missing_spec (a b : LR) : missing (encode a) (encode b) = (Finset.range 17 \ (a∪b)).card := by
  have h := packed_cost (⟨a,∅⟩ : Seam) (⟨b,∅,∅⟩ : LG)
  exact h

def total (l r : Costed) : Nat := l.2+r.2+missing l.1.x r.1.y+missing l.1.y r.1.x

theorem total_spec (l r : Seam) (a b : Nat) :
    total (encodeState l,a) (encodeState r,b) = joinedCost (Finset.range 17) l r a b := by
  simp only [total,encodeState,missing_spec,joinedCost,newHoles]
  omega

def PackedAccepts (base : Seam) (budget : Nat) (left right : List Costed) : Prop :=
  ∃ l ∈ left, ∃ r ∈ right, PackedJoin base l.1 r.1 ∧ total l r ≤ budget

theorem packed_accepts_iff (base : Seam) (budget : Nat) {left right : List Costed} {ls rs : Layer Seam}
    (hl : Represents left ls) (hr : Represents right rs) :
    PackedAccepts base budget left right ↔ Accepts (Finset.range 17) base budget ls rs := by
  constructor
  · rintro ⟨⟨l,lc⟩,lm,⟨r,rc⟩,rm,join,budgetOk⟩
    obtain ⟨⟨p,pc⟩,hp,lk,cl⟩ := hl.1 _ lm
    obtain ⟨⟨q,qc⟩,hq,rk,cr⟩ := hr.1 _ rm
    change encodeState p=l at lk
    change encodeState q=r at rk
    change pc=lc at cl
    change qc=rc at cr
    subst l
    subst r
    subst lc
    subst rc
    exact ⟨_,hp,_,hq,(packed_join_iff ..).mp join,by simpa only [total_spec] using budgetOk⟩
  · rintro ⟨⟨p,pc⟩,hp,⟨q,qc⟩,hq,join,budgetOk⟩
    obtain ⟨⟨l,lc⟩,lm,lk,cl⟩ := hl.2 _ hp
    obtain ⟨⟨r,rc⟩,rm,rk,cr⟩ := hr.2 _ hq
    change encodeState p=l at lk
    change encodeState q=r at rk
    subst l
    subst r
    refine ⟨_,lm,_,rm,(packed_join_iff ..).mpr join,?_⟩
    rw [total_spec]
    unfold joinedCost at budgetOk ⊢
    dsimp only at budgetOk
    change lc≤pc at cl
    change rc≤qc at cr
    omega

end CapDP.LowerBits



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



/-! A registered residual family takes genuine edges of both minimum-cost
half transfers, with the physical hole ledger in every finalized column. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerTransfer
open CapDP.LowerBits (physicalEdges)

def width (rev : Bool) : Nat := if rev then 15 else 16
abbrev normalized (F : Family) (rev : Bool) := chart F 16 (width rev) rev
abbrev normalizedValid {F : Family} (valid : IsPacking 33 F) (rev : Bool) :=
  chart_packing valid 16 (width rev) rev

def pre (F : Family) (rev : Bool) (c : Nat) : Finset Nat :=
  (Finset.range 17).filter fun r => 16+r ∈ actualMask F 16 (absCol rev c)

def holeRows (F : Family) (rev : Bool) (c : Nat) : Finset Nat :=
  (Finset.range 17).filter fun r => world 16 rev (r,c) ∈ holes 33 F

theorem normalized_columns {F : Family} {rev : Bool} {r c : Nat}
    (h : (r,c) ∈ covered (normalized F rev)) : c < width rev + 2 := by
  obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp h
  obtain ⟨t,chosen,rfl⟩ := (mem_chart ..).mp hs
  have hw := chosen.2.1
  have bd := (mem_shape (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val)
    (b:=t.2.2.2.val) (by omega) (by omega)).mp hp
  omega

theorem normalized_coverage (F : Family) (rev : Bool) :
    upperCovered (normalized F rev) 15 = covered (normalized F rev) := by
  apply Finset.Subset.antisymm (upper_subset _ _)
  intro p hp
  obtain ⟨s,hs,hit⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨t,chosen,rfl⟩ := (mem_chart ..).mp hs
  have hr := chosen.1
  exact shape_in_upper (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val) (b:=t.2.2.2.val)
    (by omega) (by omega) (by omega) (by omega) hs hit

theorem physical_column {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r c : Nat)
    (hc : c < width rev) : world 16 rev (r,c) ∈ covered F ↔
      16+r ∈ actualMask F 16 (absCol rev c) ∨ (r,c) ∈ covered (normalized F rev) := by
  cases rev
  · have cut := registered_split valid 16 r c (by simpa [width] using lt_trans hc (by decide : 16 < 33))
    have no : (r,32-c) ∉ covered (normalized F true) := by
      intro h
      have lim := normalized_columns h
      simp [width] at lim hc
      omega
    change (r,32-c) ∉ covered (chart F 16 15 true) at no
    exact cut.trans (or_congr Iff.rfl (or_iff_left no))
  · have cc : c < 15 := hc
    have undo : 32-(32-c)=c := by omega
    have cut := registered_split valid 16 r (32-c) (by omega)
    have no : (r,32-c) ∉ covered (normalized F false) := by
      intro h
      have lim := normalized_columns h
      simp [width] at lim
      omega
    rw [undo] at cut
    change (r,32-c) ∉ covered (chart F 16 16 false) at no
    exact cut.trans (or_congr Iff.rfl (or_iff_right no))

noncomputable abbrev grp {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :=
  actualGroup (normalizedValid valid rev) 15 c

noncomputable abbrev lag {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c n : Nat) :=
  aged (normalizedValid valid rev) 15 c n

noncomputable def state {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) : Seam :=
  ⟨pre F rev c ∪ ((lag valid rev c 2).last ∪ (lag valid rev c 1).middle),
   pre F rev (c+1) ∪ (lag valid rev c 1).last⟩

theorem lag_zero {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    lag valid rev c 0 = grp valid rev c := by simp [lag,grp,aged]

theorem lag_succ_one {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    lag valid rev (c+1) 1 = grp valid rev c := by simp [lag,grp,aged]

theorem lag_succ_two {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    lag valid rev (c+1) 2 = lag valid rev c 1 := by
  by_cases h : 1 ≤ c
  · simp only [lag,aged,if_pos h,if_pos (show 2 ≤ c+1 by omega),show c+1-2=c-1 by omega]
  · simp only [lag,aged,if_neg h,if_neg (show ¬2 ≤ c+1 by omega)]

theorem grp_in {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c < width rev) : grp valid rev c ∈ groups (tilesAt 15) := by
  have hw : width rev ≤ 16 := by cases rev <;> decide
  have pick := selected_mem (chosen_selection (normalizedValid valid rev) 15 c)
  simpa only [grp,actualGroup,columnTiles,if_pos (show c+3 ≤ 33 by omega)] using pick

theorem group_avoids_pre {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c d : Nat)
    (hd : d < 3) : Disjoint (pre F rev (c+d)) (lane (grp valid rev c) d) := by
  apply Finset.disjoint_left.mpr
  intro r fixed used
  have hp := (mem_stamp_lane c _ r d hd).mpr used
  rw [actualGroup_stamp] at hp
  obtain ⟨tile,_,chosen,point⟩ := (mem_poolCover ..).mp hp
  have hit : (r,c+d) ∈ covered (normalized F rev) := Finset.mem_biUnion.mpr ⟨_,chosen,point⟩
  exact actual_chart_disjoint valid hit ((mem_actualMask ..).mp (Finset.mem_filter.mp fixed).2).1

theorem registered_allowed {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    LowerBits.allowed (state valid rev c) (pre F rev (c+2)) (grp valid rev c) := by
  have p₀ := group_avoids_pre valid rev c 0 (by decide)
  have p₁ := group_avoids_pre valid rev c 1 (by decide)
  have p₂ := group_avoids_pre valid rev c 2 (by decide)
  change Disjoint (pre F rev c) (grp valid rev c).first at p₀
  change Disjoint (pre F rev (c+1)) (grp valid rev c).middle at p₁
  change Disjoint (pre F rev (c+2)) (grp valid rev c).last at p₂
  have a := actual_fit (normalizedValid valid rev) 15 c
  obtain ⟨d₂,d₁,d₀,_⟩ := a
  refine ⟨?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro r hr hg
    rcases Finset.mem_union.mp hr with fixed | prior
    · exact Finset.disjoint_left.mp p₀ fixed hg
    · rcases Finset.mem_union.mp prior with old | last
      · exact Finset.disjoint_left.mp d₂ old hg
      · exact Finset.disjoint_left.mp d₁ last hg
  · apply Finset.disjoint_left.mpr
    intro r hr hg
    rcases Finset.mem_union.mp hr with fixed | prior
    · exact Finset.disjoint_left.mp p₁ fixed hg
    · exact Finset.disjoint_left.mp d₀ prior hg
  · exact p₂

theorem registered_next {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    LowerBits.newState (state valid rev c) (pre F rev (c+2)) (grp valid rev c) =
      state valid rev (c+1) := by
  simp [LowerBits.newState,state,lag_succ_one,lag_succ_two,Finset.union_assoc]

theorem registered_charge_rows {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c < width rev) :
    Finset.range 17 \ ((state valid rev c).first ∪ (grp valid rev c).first) = holeRows F rev c := by
  ext r
  by_cases row : r < 17
  · have hw : width rev ≤ 16 := by cases rev <;> decide
    have ac : absCol rev c < 33 := by cases rev <;> simp [absCol] <;> omega
    have here : world 16 rev (r,c) ∈ board 33 := mem_board.mpr ⟨by change 16+r<33; omega,ac⟩
    have cov := physical_column valid rev r c hc
    have ages := upper_ages (normalizedValid valid rev) 15 c r
    rw [normalized_coverage] at ages
    change (r,c) ∈ covered (normalized F rev) ↔ r ∈ (lag valid rev c 2).last ∨
      r ∈ (lag valid rev c 1).middle ∨ r ∈ (lag valid rev c 0).first at ages
    rw [lag_zero] at ages
    have fixed : r ∈ pre F rev c ↔ 16+r ∈ actualMask F 16 (absCol rev c) := by
      simp only [pre,Finset.mem_filter,Finset.mem_range,row,true_and]
    have filled : r ∈ (state valid rev c).first ∪ (grp valid rev c).first ↔
        world 16 rev (r,c) ∈ covered F := by
      change r ∈ ((pre F rev c ∪ ((lag valid rev c 2).last ∪ (lag valid rev c 1).middle)) ∪
        (grp valid rev c).first) ↔ _
      simp only [Finset.mem_union,or_assoc]
      exact (or_congr fixed ages.symm).trans cov.symm
    simp only [Finset.mem_sdiff,Finset.mem_range,holeRows,Finset.mem_filter,holes,
      row,here,true_and,filled]
  · simp [holeRows,row]

theorem registered_edge {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c < width rev) :
    (state valid rev (c+1),(holeRows F rev c).card) ∈
      physicalEdges (tilesAt 15) (pre F rev (c+2)) (state valid rev c) := by
  apply Finset.mem_image.mpr
  exact ⟨_,Finset.mem_filter.mpr ⟨grp_in valid rev c hc,registered_allowed valid rev c⟩,
    Prod.ext (registered_next valid rev c) (congrArg Finset.card (registered_charge_rows valid rev c hc))⟩

def steps (F : Family) (rev : Bool) : Nat → Nat → List (Seam → Layer Seam)
  | 0,_ => []
  | n+1,c => physicalEdges (tilesAt 15) (pre F rev (c+2)) :: steps F rev n (c+1)

def coreCost (F : Family) (rev : Bool) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,c => (holeRows F rev c).card + coreCost F rev n (c+1)

theorem follow {F : Family} (valid : IsPacking 33 F) (rev : Bool) (n c : Nat)
    (bound : c+n ≤ width rev) (start : Layer Seam) (paid : Nat)
    (hstart : (state valid rev c,paid) ∈ start) :
    (state valid rev (c+n),paid+coreCost F rev n c) ∈
      run false (steps F rev n c) start := by
  induction n generalizing c start paid with
  | zero => simpa [run,steps,coreCost] using hstart
  | succ n ih =>
    have edge := registered_edge valid rev c (by omega)
    have next : (state valid rev (c+1),paid+(holeRows F rev c).card) ∈
        extend start (physicalEdges (tilesAt 15) (pre F rev (c+2))) :=
      Finset.mem_biUnion.mpr ⟨_,hstart,Finset.mem_image.mpr ⟨_,edge,rfl⟩⟩
    have finish := ih (c+1) (by omega) _ _ next
    simpa only [steps,run,Bool.false_eq_true,↓reduceIte,coreCost,Nat.add_assoc,
      show c+1+n=c+(n+1) by omega] using finish

def seed (F : Family) (rev : Bool) : Layer Seam := {(⟨pre F rev 0,pre F rev 1⟩,0)}

theorem registered_half {F : Family} (valid : IsPacking 33 F) (rev : Bool) :
    (state valid rev (width rev),coreCost F rev (width rev) 0) ∈
      run false (steps F rev (width rev) 0) (seed F rev) := by
  have initial : (state valid rev 0,0) ∈ seed F rev := by simp [state,seed,lag,aged,emptyGroup]
  simpa using follow valid rev (width rev) 0 (by omega) (seed F rev) 0 initial

end CapDP.LowerPhysical



/-! The two registered residual endpoints meet in absolute columns 16,17.
Both descriptions of the seam contain precisely the same inherited cells. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerTransfer

theorem group_stops {F : Family} (valid : IsPacking 33 F) (rev : Bool) {c : Nat}
    (beyond : width rev ≤ c) (d : Nat) (hd : d < 3) (r : Nat) :
    r ∉ lane (grp valid rev c) d := by
  intro hit
  have hs := (mem_stamp_lane c _ r d hd).mpr hit
  rw [actualGroup_stamp] at hs
  obtain ⟨g,legal,hF,_⟩ := (mem_poolCover ..).mp hs
  obtain ⟨i,_,a,b,rfl⟩ := legal_origin legal
  rw [stamp_tile] at hF
  obtain ⟨t,chosen,eq⟩ := (mem_chart ..).mp hF
  have id := anchor_orient_injective (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val)
    (b:=t.2.2.2.val) (by omega) (by omega) (bit_le a) (bit_le b) eq
  have bound := chosen.2.1
  omega

theorem covered_by_ages {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r c : Nat) :
    (r,c) ∈ covered (normalized F rev) ↔ r ∈ (lag valid rev c 2).last ∨
      r ∈ (lag valid rev c 1).middle ∨ r ∈ (grp valid rev c).first := by
  have h := upper_ages (normalizedValid valid rev) 15 c r
  rw [normalized_coverage] at h
  change _ ↔ _ ∨ _ ∨ r ∈ (lag valid rev c 0).first at h
  rwa [lag_zero] at h

noncomputable abbrev endpoint {F : Family} (valid : IsPacking 33 F) (rev : Bool) :=
  state valid rev (width rev)

theorem endpoint_first {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r : Nat) :
    r ∈ (endpoint valid rev).first ↔ r ∈ pre F rev (width rev) ∨
      (r,width rev) ∈ covered (normalized F rev) := by
  have h := covered_by_ages valid rev r (width rev)
  have no := group_stops valid rev (le_refl _) 0 (by decide) r
  change r ∉ (grp valid rev (width rev)).first at no
  simp only [endpoint,state,Finset.mem_union]
  tauto

theorem endpoint_second {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r : Nat) :
    r ∈ (endpoint valid rev).second ↔ r ∈ pre F rev (width rev+1) ∨
      (r,width rev+1) ∈ covered (normalized F rev) := by
  have h := covered_by_ages valid rev r (width rev+1)
  rw [lag_succ_two,lag_succ_one] at h
  have z := group_stops valid rev (show width rev ≤ width rev+1 by omega) 0 (by decide) r
  have m := group_stops valid rev (le_refl _) 1 (by decide) r
  change r ∉ (grp valid rev (width rev+1)).first at z
  change r ∉ (grp valid rev (width rev)).middle at m
  simp only [endpoint,state,Finset.mem_union]
  tauto

theorem opposite_disjoint {F : Family} (valid : IsPacking 33 F) {r c : Nat}
    (hc : c < 33) (left : (r,c) ∈ covered (normalized F false))
    (right : (r,32-c) ∈ covered (normalized F true)) : False := by
  obtain ⟨s,hs,ps⟩ := Finset.mem_biUnion.mp left
  obtain ⟨t,ht,pt⟩ := Finset.mem_biUnion.mp right
  obtain ⟨l,hl,rfl⟩ := (mem_chart ..).mp hs
  obtain ⟨u,hu,rfl⟩ := (mem_chart ..).mp ht
  have le := shape_image 16 false l.1.val l.2.1.val l.2.2.1.val l.2.2.2.val
    (by omega) (by omega) (by omega)
  have re := shape_image 16 true u.1.val u.2.1.val u.2.2.1.val u.2.2.2.val
    (by omega) (by omega) (by omega)
  have ne : (slotShape l).image (world 16 false) ≠ (slotShape u).image (world 16 true) := by
    intro eq
    unfold slotShape at eq
    rw [le,re] at eq
    have jl : l.2.1.val < 16 := hl.2.1
    have jr : u.2.1.val < 15 := hu.2.1
    have cols := (anchor_orient_injective (by omega) (by change l.2.2.2.val≤1; omega)
      (by omega) (by change 1-u.2.2.2.val≤1; omega) eq).2.1
    change l.2.1.val=30-u.2.1.val at cols
    omega
  have lp : (16+r,c) ∈ (slotShape l).image (world 16 false) := Finset.mem_image.mpr ⟨_,ps,rfl⟩
  have rp : (16+r,c) ∈ (slotShape u).image (world 16 true) := by
    refine Finset.mem_image.mpr ⟨_,pt,?_⟩
    change (16+r,32-(32-c))=(16+r,c)
    rw [show 32-(32-c)=c by omega]
  exact Finset.disjoint_left.mp (valid.2 hl.2.2 hu.2.2 ne) lp rp

def base (F : Family) : Seam := ⟨pre F false 16,pre F false 17⟩

theorem pre_at (F : Family) (rev : Bool) (r c : Nat) : r ∈ pre F rev c ↔
    r < 17 ∧ 16+r ∈ actualMask F 16 (absCol rev c) := by simp [pre]

theorem right_pre16 (F : Family) : pre F true 16 = pre F false 16 := rfl
theorem right_pre15 (F : Family) : pre F true 15 = pre F false 17 := rfl

theorem seam_join {F : Family} (valid : IsPacking 33 F) :
    Joinable (base F) (endpoint valid false) (endpoint valid true) := by
  constructor
  · ext r
    rw [Finset.mem_inter,endpoint_first,endpoint_second]
    change (r ∈ pre F false 16 ∨ (r,16) ∈ covered (normalized F false)) ∧
      (r ∈ pre F true 16 ∨ (r,16) ∈ covered (normalized F true)) ↔ r ∈ pre F false 16
    rw [right_pre16]
    have disj := @opposite_disjoint F valid r 16 (by decide)
    change ((r,16) ∈ covered (normalized F false) → (r,16) ∈ covered (normalized F true) → False) at disj
    tauto
  · ext r
    rw [Finset.mem_inter,endpoint_second,endpoint_first]
    change (r ∈ pre F false 17 ∨ (r,17) ∈ covered (normalized F false)) ∧
      (r ∈ pre F true 15 ∨ (r,15) ∈ covered (normalized F true)) ↔ r ∈ pre F false 17
    rw [right_pre15]
    have disj := @opposite_disjoint F valid r 17 (by decide)
    change ((r,17) ∈ covered (normalized F false) → (r,15) ∈ covered (normalized F true) → False) at disj
    tauto

theorem seam_missing {F : Family} (valid : IsPacking 33 F) :
    Finset.range 17 \ ((endpoint valid false).first ∪ (endpoint valid true).second) =
      holeRows F false 16 ∧
    Finset.range 17 \ ((endpoint valid false).second ∪ (endpoint valid true).first) =
      holeRows F false 17 := by
  constructor
  · ext r
    by_cases hr : r < 17
    · have hit := registered_split valid 16 r 16 (by decide)
      have on : world 16 false (r,16) ∈ board 33 := mem_board.mpr ⟨by change 16+r<33; omega,by change 16<33; decide⟩
      simp only [Finset.mem_sdiff,Finset.mem_range,hr,true_and,Finset.mem_union,endpoint_first,
        endpoint_second,holeRows,Finset.mem_filter,holes,on,pre_at]
      change ¬((16+r ∈ actualMask F 16 16 ∨ (r,16) ∈ covered (normalized F false)) ∨
        16+r ∈ actualMask F 16 16 ∨ (r,16) ∈ covered (normalized F true)) ↔ (16+r,16) ∉ covered F
      tauto
    · simp [holeRows,hr]
  · ext r
    by_cases hr : r < 17
    · have hit := registered_split valid 16 r 17 (by decide)
      have on : world 16 false (r,17) ∈ board 33 := mem_board.mpr ⟨by change 16+r<33; omega,by change 17<33; decide⟩
      simp only [Finset.mem_sdiff,Finset.mem_range,hr,true_and,Finset.mem_union,endpoint_second,
        endpoint_first,holeRows,Finset.mem_filter,holes,on,pre_at]
      change ¬((16+r ∈ actualMask F 16 17 ∨ (r,17) ∈ covered (normalized F false)) ∨
        16+r ∈ actualMask F 16 17 ∨ (r,15) ∈ covered (normalized F true)) ↔ (16+r,17) ∉ covered F
      tauto
    · simp [holeRows,hr]

theorem seam_missing_card {F : Family} (valid : IsPacking 33 F) :
    newHoles (Finset.range 17) (endpoint valid false) (endpoint valid true) =
      (holeRows F false 16).card + (holeRows F false 17).card := by
  rw [newHoles,(seam_missing valid).1,(seam_missing valid).2]

/-- Package the two physical witnesses while the layer and cost families are
still variables. The proof works for any pair of finite state layers. -/
private theorem abstract_acceptance (core : Finset Nat) (base : Seam) (B : Nat)
    (A K : Bool → Layer Seam) (s : Bool → Seam) (c : Bool → Nat)
    (actual : ∀ v, (s v,c v) ∈ A v) (keep : ∀ v, Covers (K v) (A v))
    (join : Joinable base (s false) (s true))
    (cost : joinedCost core (s false) (s true) (c false) (c true) ≤ B) :
    Accepts core base B (K false) (K true) := by
  apply accepts_of_covers (keep false) (keep true)
  exact ⟨(s false,c false),actual false,(s true,c true),actual true,join,cost⟩

def halfLayer (F : Family) (rev prune : Bool) : Layer Seam :=
  run prune (steps F rev (width rev) 0) (seed F rev)

theorem covers_half (F : Family) (rev : Bool) :
    Covers (halfLayer F rev true) (halfLayer F rev false) :=
  run_covers (steps F rev (width rev) 0)
    (show Covers (seed F rev) (seed F rev) from fun p hp => ⟨p,hp,rfl,le_rfl⟩)

/-- The two physical endpoints really occur, with the exact charges and no
new seam collision. Minimum-cost pruning preserves their acceptance. -/
theorem registered_acceptance {F : Family} (valid : IsPacking 33 F) (budget : Nat)
    (bound : coreCost F false 16 0 + coreCost F true 15 0 +
      ((holeRows F false 16).card + (holeRows F false 17).card) ≤ budget) :
    Accepts (Finset.range 17) (base F) budget (halfLayer F false true) (halfLayer F true true) := by
  have actual (rev : Bool) : (endpoint valid rev,coreCost F rev (width rev) 0) ∈ halfLayer F rev false :=
    registered_half valid rev
  have cost : joinedCost (Finset.range 17) (endpoint valid false) (endpoint valid true)
      (coreCost F false 16 0) (coreCost F true 15 0) ≤ budget := by
    simpa only [joinedCost,seam_missing_card valid] using bound
  exact abstract_acceptance (Finset.range 17) (base F) budget
    (fun rev => halfLayer F rev false) (fun rev => halfLayer F rev true) (endpoint valid)
    (fun rev => coreCost F rev (width rev) 0) actual (covers_half F) (seam_join valid) cost

end CapDP.LowerPhysical



/-! Count the original lower holes by the two outer sweeps and the seam.
The bridge also records the pointwise implications of a clear middle cross. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot CapDP.LowerTransfer

def lowerHoles (F : Family) : Tile := (holes 33 F).filter (fun p => 16 ≤ p.1)
def columnPoints (F : Family) (c : Nat) : Tile :=
  (holeRows F false c).image (fun r => (16+r,c))

theorem mem_columnPoints (F : Family) (r c j : Nat) :
    (r,j) ∈ columnPoints F c ↔ (r,j) ∈ lowerHoles F ∧ c=j := by
  constructor
  · intro hp
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hp
    have er : 16+u=r := congrArg Prod.fst eq
    have ec : c=j := congrArg Prod.snd eq
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hu
    change (16+u,c) ∈ holes 33 F at h
    exact ⟨Finset.mem_filter.mpr ⟨by simpa only [er,ec] using h,by change 16≤r; omega⟩,ec⟩
  · rintro ⟨hp,ec⟩
    subst c
    obtain ⟨hit,ge⟩ := Finset.mem_filter.mp hp
    have bd := mem_board.mp (Finset.mem_sdiff.mp hit).1
    change 16 ≤ r at ge
    change r < 33 ∧ j < 33 at bd
    have eq : 16+(r-16)=r := by omega
    refine Finset.mem_image.mpr ⟨r-16,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,?_⟩
    · change (16+(r-16),j) ∈ holes 33 F
      rwa [eq]
    · rw [eq]

theorem lower_columns (F : Family) :
    (Finset.range 33).biUnion (columnPoints F) = lowerHoles F := by
  ext p
  obtain ⟨r,c⟩ := p
  constructor
  · intro h
    obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp h
    exact ((mem_columnPoints F r j c).mp hit).1
  · intro h
    have hc := (mem_board.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_range.mpr hc,(mem_columnPoints F r c c).mpr ⟨h,rfl⟩⟩

theorem lower_column_count (F : Family) :
    (lowerHoles F).card = ∑ c ∈ Finset.range 33, (holeRows F false c).card := by
  rw [←lower_columns]
  have dj : ((Finset.range 33 : Finset Nat) : Set Nat).PairwiseDisjoint (columnPoints F) := by
    intro c _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨r,v⟩ x y
    exact ne (((mem_columnPoints F r c v).mp x).2.trans ((mem_columnPoints F r j v).mp y).2.symm)
  rw [Finset.card_biUnion dj]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.card_image_of_injective
  intro r u eq
  have e : 16+r=16+u := congrArg Prod.fst eq
  omega

def countFrom (f : Nat → Nat) (rev : Bool) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,c => f (absCol rev c) + countFrom f rev n (c+1)

theorem holeRows_abs (F : Family) (rev : Bool) (c : Nat) :
    holeRows F rev c = holeRows F false (absCol rev c) := by rfl

theorem cost_absolute (F : Family) (rev : Bool) (n c : Nat) :
    coreCost F rev n c = countFrom (fun j => (holeRows F false j).card) rev n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [coreCost,countFrom,holeRows_abs F rev c,ih]

def columnSum (f : Nat → Nat) (n : Nat) : Nat := ∑ i ∈ Finset.range n, f i

theorem prefix_succ (f : Nat → Nat) (n : Nat) : columnSum f (n+1) = columnSum f n + f n := by
  exact Finset.sum_range_succ _ _

theorem forward_prefix (f : Nat → Nat) (n c : Nat) :
    columnSum f c + countFrom f false n c = columnSum f (c+n) := by
  induction n generalizing c with
  | zero => simp [countFrom]
  | succ n ih =>
    have h := ih (c+1)
    rw [prefix_succ] at h
    change columnSum f c + (f c + countFrom f false n (c+1)) = columnSum f (c+(n+1))
    rw [show c+(n+1)=c+1+n by omega]
    omega

theorem backward_prefix (f : Nat → Nat) (n c : Nat) (fit : c+n ≤ 33) :
    countFrom f true n c + columnSum f (33-c-n) = columnSum f (33-c) := by
  induction n generalizing c with
  | zero => simp [countFrom]
  | succ n ih =>
    have h := ih (c+1) (by omega)
    have next : 33-(c+1)=32-c := by omega
    have rest : 33-(c+1)-n=33-c-(n+1) := by omega
    rw [rest,next] at h
    have p := prefix_succ f (32-c)
    rw [show 32-c+1=33-c by omega] at p
    change (f (32-c) + countFrom f true n (c+1)) + columnSum f (33-c-(n+1)) = columnSum f (33-c)
    omega

theorem prefix_zero (f : Nat → Nat) : columnSum f 0 = 0 := by simp [columnSum]

/-- The two sweep intervals meet at columns sixteen and seventeen. -/
theorem account (f : Nat → Nat) :
    countFrom f false 16 0 + countFrom f true 15 0 + (f 16 + f 17) =
      ∑ c ∈ Finset.range 33, f c := by
  have left := forward_prefix f 16 0
  rw [prefix_zero] at left
  change 0 + countFrom f false 16 0 = columnSum f 16 at left
  have right := backward_prefix f 15 0 (by decide)
  change countFrom f true 15 0 + columnSum f 18 = columnSum f 33 at right
  have a := prefix_succ f 16
  have b := prefix_succ f 17
  change columnSum f 17 = columnSum f 16 + f 16 at a
  change columnSum f 18 = columnSum f 17 + f 17 at b
  change _ = columnSum f 33
  omega

theorem full_lower_ledger (F : Family) :
    coreCost F false 16 0 + coreCost F true 15 0 +
      ((holeRows F false 16).card + (holeRows F false 17).card) = (lowerHoles F).card := by
  rw [cost_absolute,cost_absolute,lower_column_count]
  exact account _

theorem top_lower_partition (F : Family) :
    ((holes 33 F).filter (fun p => p.1 < 16)).card + (lowerHoles F).card = (holes 33 F).card := by
  let T := (holes 33 F).filter (fun p => p.1 < 16)
  have disj : Disjoint T (lowerHoles F) := by
    apply Finset.disjoint_left.mpr
    intro p a b
    exact (Nat.not_lt_of_ge (Finset.mem_filter.mp b).2) (Finset.mem_filter.mp a).2
  have cover : T ∪ lowerHoles F = holes 33 F := by
    ext p
    simp only [T,lowerHoles,Finset.mem_union,Finset.mem_filter]
    by_cases h : p.1 < 16
    · tauto
    · have h' : 16 ≤ p.1 := by omega
      tauto
  calc
    _ = (T ∪ lowerHoles F).card := (Finset.card_union_of_disjoint disj).symm
    _ = _ := congrArg Finset.card cover

theorem registered_lower_budget {F : Family} (valid : IsPacking 33 F) (budget : Nat)
    (bound : (lowerHoles F).card ≤ budget) :
    Accepts (Finset.range 17) (base F) budget
      (halfLayer F false true) (halfLayer F true true) := by
  apply registered_acceptance valid budget
  rwa [full_lower_ledger]

theorem no_row_zero (F : Family) (rev : Bool) (c : Nat)
    (clear : ∀ p ∈ holes 33 F, p.1 ≠ 16) : 0 ∉ holeRows F rev c := by
  intro h
  exact clear _ (Finset.mem_filter.mp h).2 rfl

theorem no_seam_column (F : Family) (clear : ∀ p ∈ holes 33 F, p.2 ≠ 16) :
    holeRows F false 16 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  exact clear _ (Finset.mem_filter.mp hr).2 rfl

theorem q3443_axis_restrictions {F : Family} (valid : IsPacking 33 F)
    (clearRow : ∀ p ∈ holes 33 F, p.1 ≠ 16) (clearCol : ∀ p ∈ holes 33 F, p.2 ≠ 16) :
    Finset.range 17 \ ((endpoint valid false).first ∪ (endpoint valid true).second) = ∅ ∧
    0 ∉ Finset.range 17 \ ((endpoint valid false).second ∪ (endpoint valid true).first) ∧
    ∀ rev c, 0 ∉ holeRows F rev c := by
  rw [(seam_missing valid).1,(seam_missing valid).2,no_seam_column F clearCol]
  exact ⟨rfl,no_row_zero F false 17 clearRow,fun rev c => no_row_zero F rev c clearRow⟩

end CapDP.LowerPhysical



/-! Regional constraints of the q3443 lower geometry and their raw physical
clear-row transfer. All charges here count actual holes of the packing. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.LowerTransfer

theorem registered_cap_remainder {F : Family} (valid : IsPacking 33 F) (m : Nat)
    (all : (holes 33 F).card = 14) (cap : ((holes 33 F).filter (fun p => p.1 < 16)).card=m) :
    Accepts (Finset.range 17) (base F) (14-m)
      (halfLayer F false true) (halfLayer F true true) := by
  apply registered_lower_budget valid
  have eq := top_lower_partition F
  omega

theorem selected_columns (F : Family) (P : Nat → Prop) [DecidablePred P] :
    ((lowerHoles F).filter (fun p => P p.2)).card =
      ∑ c ∈ Finset.range 33, if P c then (holeRows F false c).card else 0 := by
  let A : Nat → Tile := fun c => if P c then columnPoints F c else ∅
  have sub (c : Nat) : A c ⊆ columnPoints F c := by by_cases h : P c <;> simp [A,h]
  have all : (Finset.range 33).biUnion A = (lowerHoles F).filter (fun p => P p.2) := by
    ext p
    obtain ⟨r,j⟩ := p
    constructor
    · intro h
      obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hh,eq⟩ := (mem_columnPoints F r c j).mp (sub c hc)
      have yes : P c := by by_contra no; simp [A,no] at hc
      exact Finset.mem_filter.mpr ⟨hh,eq ▸ yes⟩
    · intro h
      obtain ⟨hh,yes⟩ := Finset.mem_filter.mp h
      have h33 := (mem_board.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).1).2
      apply Finset.mem_biUnion.mpr
      refine ⟨j,Finset.mem_range.mpr h33,?_⟩
      simpa only [A,if_pos yes] using (mem_columnPoints F r j j).mpr ⟨hh,rfl⟩
  have dj : ((Finset.range 33 : Finset Nat) : Set Nat).PairwiseDisjoint A := by
    intro c _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨r,v⟩ x y
    exact ne (((mem_columnPoints F r c v).mp (sub c x)).2.trans
      ((mem_columnPoints F r j v).mp (sub j y)).2.symm)
  rw [←all,Finset.card_biUnion dj]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases yes : P c
  · simp only [A,if_pos yes,columnPoints]
    apply Finset.card_image_of_injective
    intro r u eq
    have e : 16+r=16+u := congrArg Prod.fst eq
    omega
  · simp [A,yes]

theorem cut_ledger (F : Family) :
    coreCost F false 16 0 = ((lowerHoles F).filter (fun p => p.2 < 16)).card ∧
    coreCost F true 15 0 + (holeRows F false 17).card =
      ((lowerHoles F).filter (fun p => 16 < p.2)).card := by
  have cut (f : Nat → Nat) (n : Nat) (hn : n ≤ 33) :
      (∑ c ∈ Finset.range 33, if c < n then f c else 0) = columnSum f n := by
    have es : (Finset.range 33).filter (fun c => c<n) = Finset.range n := by
      ext c
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [←Finset.sum_filter,es]
    rfl
  have left (f : Nat → Nat) : countFrom f false 16 0 =
      ∑ c ∈ Finset.range 33, if c < 16 then f c else 0 := by
    rw [cut _ _ (by decide)]
    simpa only [prefix_zero,Nat.zero_add] using forward_prefix f 16 0
  have right (f : Nat → Nat) : countFrom f true 15 0 + f 17 =
      ∑ c ∈ Finset.range 33, if 16 < c then f c else 0 := by
    have sum : columnSum f 33 = (∑ c ∈ Finset.range 33, if c < 17 then f c else 0) +
        (∑ c ∈ Finset.range 33, if 16<c then f c else 0) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : c < 17
      · simp [h,show ¬16<c by omega]
      · simp [h,show 16<c by omega]
    rw [cut _ _ (by decide)] at sum
    have back := backward_prefix f 15 0 (by decide)
    change countFrom f true 15 0 + columnSum f 18 = columnSum f 33 at back
    have s := prefix_succ f 17
    change columnSum f 18 = columnSum f 17 + f 17 at s
    omega
  constructor
  · rw [cost_absolute,selected_columns F (fun c => c<16)]
    exact left _
  · rw [cost_absolute,selected_columns F (fun c => 16<c)]
    exact right _

theorem strict_lower (F : Family) (clearRow : ∀ p ∈ holes 33 F, p.1 ≠ 16) :
    lowerHoles F = (holes 33 F).filter (fun p => 16 < p.1) := by
  ext p
  simp only [lowerHoles,Finset.mem_filter]
  constructor
  · rintro ⟨h,ge⟩
    have ne := clearRow _ h
    exact ⟨h,by omega⟩
  · rintro ⟨h,gt⟩
    exact ⟨h,by omega⟩

def clearEdges (pool : List GeometryTransfer.Group) (after : Finset Nat) (s : Seam) : Layer Seam :=
  ((groups pool).filter fun g => LowerBits.allowed s after g ∧ 0 ∈ s.first ∪ g.first).image
    fun g => (LowerBits.newState s after g,LowerBits.charge s g)

theorem registered_clear_edge {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c < width rev) (clear : ∀ p ∈ holes 33 F, p.1 ≠ 16) :
    (state valid rev (c+1),(holeRows F rev c).card) ∈
      clearEdges (tilesAt 15) (pre F rev (c+2)) (state valid rev c) := by
  have must : 0 ∈ (state valid rev c).first ∪ (grp valid rev c).first := by
    by_contra no
    have h := no_row_zero F rev c clear
    rw [←registered_charge_rows valid rev c hc] at h
    exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by decide),no⟩)
  apply Finset.mem_image.mpr
  exact ⟨_,Finset.mem_filter.mpr ⟨grp_in valid rev c hc,registered_allowed valid rev c,must⟩,
    Prod.ext (registered_next valid rev c) (congrArg Finset.card (registered_charge_rows valid rev c hc))⟩

def clearSteps (F : Family) (rev : Bool) : Nat → Nat → List (Seam → Layer Seam)
  | 0,_ => []
  | n+1,c => clearEdges (tilesAt 15) (pre F rev (c+2)) :: clearSteps F rev n (c+1)

theorem clear_follow {F : Family} (valid : IsPacking 33 F) (rev : Bool) (n c : Nat)
    (bound : c+n ≤ width rev) (start : Layer Seam) (paid : Nat)
    (clear : ∀ p ∈ holes 33 F, p.1 ≠ 16) (hstart : (state valid rev c,paid) ∈ start) :
    (state valid rev (c+n),paid+coreCost F rev n c) ∈
      run false (clearSteps F rev n c) start := by
  induction n generalizing c start paid with
  | zero => simpa [run,clearSteps,coreCost] using hstart
  | succ n ih =>
    have edge := registered_clear_edge valid rev c (by omega) clear
    have next : (state valid rev (c+1),paid+(holeRows F rev c).card) ∈
        extend start (clearEdges (tilesAt 15) (pre F rev (c+2))) :=
      Finset.mem_biUnion.mpr ⟨_,hstart,Finset.mem_image.mpr ⟨_,edge,rfl⟩⟩
    have finish := ih (c+1) (by omega) _ _ next
    simpa only [clearSteps,run,Bool.false_eq_true,↓reduceIte,coreCost,Nat.add_assoc,
      show c+1+n=c+(n+1) by omega] using finish

theorem registered_clear_half {F : Family} (valid : IsPacking 33 F) (rev : Bool)
    (clear : ∀ p ∈ holes 33 F, p.1 ≠ 16) :
    (endpoint valid rev,coreCost F rev (width rev) 0) ∈
      run false (clearSteps F rev (width rev) 0) (seed F rev) := by
  have initial : (state valid rev 0,0) ∈ seed F rev := by simp [state,seed,lag,PhysicalProjection.aged,emptyGroup]
  simpa using clear_follow valid rev (width rev) 0 (by omega) (seed F rev) 0 clear initial

/-- This predicate keeps large concrete iterators outside
the elaboration of a purely logical pair of witnesses. -/
def RegionalPair (base : Seam) (L R : Layer Seam) : Prop :=
  ∃ l : Seam × Nat, l ∈ L ∧ ∃ r : Seam × Nat, r ∈ R ∧ Joinable base l.1 r.1 ∧ l.2 ≤ 4 ∧
    r.2 + (Finset.range 17 \ (l.1.second ∪ r.1.first)).card ≤ 3 ∧
    Finset.range 17 \ (l.1.first ∪ r.1.second) = ∅ ∧
    0 ∉ Finset.range 17 \ (l.1.second ∪ r.1.first)

private theorem kept_regional_pair (base l r : Seam) (lc rc : Nat)
    (L R K M : Layer Seam) (left : Covers K L) (right : Covers M R)
    (lm : (l,lc) ∈ L) (rm : (r,rc) ∈ R) (join : Joinable base l r)
    (west : lc ≤ 4) (east : rc+(Finset.range 17 \ (l.second ∪ r.first)).card ≤ 3)
    (empty : Finset.range 17 \ (l.first ∪ r.second) = ∅)
    (axis : 0 ∉ Finset.range 17 \ (l.second ∪ r.first)) : RegionalPair base K M := by
  obtain ⟨a,ha,ak,ac⟩ := left (l,lc) lm
  obtain ⟨b,hb,bk,bc⟩ := right (r,rc) rm
  change a.1=l at ak
  change b.1=r at bk
  change a.2≤lc at ac
  change b.2≤rc at bc
  refine ⟨a,ha,b,hb,?_,ac.trans west,?_,?_,?_⟩
  · simpa only [ak,bk] using join
  · rw [ak,bk]
    omega
  · simpa only [ak,bk] using empty
  · simpa only [ak,bk] using axis

private theorem abstract_regional_pair (base : Seam) (A K : Bool → Layer Seam)
    (s : Bool → Seam) (cost : Bool → Nat)
    (points : ∀ v, (s v,cost v) ∈ A v) (keep : ∀ v, Covers (K v) (A v))
    (join : Joinable base (s false) (s true)) (west : cost false ≤ 4)
    (east : cost true+(Finset.range 17 \ ((s false).second ∪ (s true).first)).card ≤ 3)
    (empty : Finset.range 17 \ ((s false).first ∪ (s true).second) = ∅)
    (axis : 0 ∉ Finset.range 17 \ ((s false).second ∪ (s true).first)) :
    RegionalPair base (K false) (K true) :=
  kept_regional_pair base (s false) (s true) (cost false) (cost true) (A false) (A true)
    (K false) (K true) (keep false) (keep true) (points false) (points true) join west east empty axis

def clearLayer (F : Family) (rev prune : Bool) : Layer Seam :=
  run prune (clearSteps F rev (width rev) 0) (seed F rev)

theorem covers_clear (F : Family) (rev : Bool) :
    Covers (clearLayer F rev true) (clearLayer F rev false) :=
  run_covers (clearSteps F rev (width rev) 0)
    (show Covers (seed F rev) (seed F rev) from fun p hp => ⟨p,hp,rfl,le_rfl⟩)

theorem q3443_lower_pair {F : Family} (valid : IsPacking 33 F)
    (clearRow : ∀ p ∈ holes 33 F, p.1 ≠ 16) (clearCol : ∀ p ∈ holes 33 F, p.2 ≠ 16)
    (west : (((holes 33 F).filter (fun p => 16 < p.1)).filter (fun p => p.2 < 16)).card = 4)
    (east : (((holes 33 F).filter (fun p => 16 < p.1)).filter (fun p => 16 < p.2)).card = 3) :
    RegionalPair (base F) (clearLayer F false true) (clearLayer F true true) := by
  have actual (rev : Bool) : (endpoint valid rev,coreCost F rev (width rev) 0) ∈ clearLayer F rev false :=
    registered_clear_half valid rev clearRow
  obtain ⟨w,e⟩ := cut_ledger F
  rw [strict_lower F clearRow,west] at w
  rw [strict_lower F clearRow,east] at e
  obtain ⟨no16,no0,_⟩ := q3443_axis_restrictions valid clearRow clearCol
  have bound : coreCost F true 15 0 +
      (Finset.range 17 \ ((endpoint valid false).second ∪ (endpoint valid true).first)).card ≤ 3 := by
    rw [(seam_missing valid).2]
    exact e.le
  exact abstract_regional_pair (base F) (fun rev => clearLayer F rev false)
    (fun rev => clearLayer F rev true) (endpoint valid) (fun rev => coreCost F rev (width rev) 0)
    actual (covers_clear F) (seam_join valid) w.le bound no16 no0

end CapDP.LowerPhysical



/-! A physical column transition lifts to a certified symbolic frontier inclusion. -/
namespace CapDP.PhysicalImage
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.RowGeometry
open CapDP.RowMachine CapDP.SymbolicImage CapDP.IndexedImage
abbrev Gp := CapDP.GeometryTransfer.Group

def pairBits (x y : Bool) : PairDigit :=
  let h (a b : Bool) : a.toNat + 2*b.toNat < 4 := by cases a <;> cases b <;> decide
  ⟨x.toNat+2*y.toNat,h x y⟩

def carryDigit (s : Boundary) (r : Nat) : PairDigit :=
  pairBits (decide (r∈s.now)) (decide (r∈s.next))

theorem pair_low (x y : Bool) : (pairBits x y).val.testBit 0=x := by cases x <;> cases y <;> decide
theorem pair_high (x y : Bool) : (pairBits x y).val.testBit 1=y := by cases x <;> cases y <;> decide

theorem bool_ext {a b : Bool} (h : (a=true ↔ b=true)) : a=b := by cases a <;> cases b <;> simp_all

theorem group_bit (g : Gp) (r d : Nat) (hd : d<3) :
    (digit g r).val.testBit d = decide (r∈lane g d) := by
  apply bool_ext
  have eq := Finset.ext_iff.mp (digit_exact g r) d
  simpa only [rows,rasterRows,Finset.mem_filter,Finset.mem_range,hd,true_and,decide_eq_true_eq] using eq

private theorem first_lane (g : Gp) : lane g 0=g.first := rfl
private theorem middle_lane (g : Gp) : lane g 1=g.middle := rfl

theorem current_bit (s : Boundary) (g : Gp) (r : Nat) :
    merged (carryDigit s r) (digit g r) = decide (r∈s.now∪g.first) := by
  apply bool_ext
  simp only [merged,carryDigit,pair_low,group_bit g r 0 (by decide),first_lane,
    Bool.or_eq_true,decide_eq_true_eq,Finset.mem_union]

theorem next_digit (s : Boundary) (g : Gp) (r : Nat) :
    destDigit (carryDigit s r) (digit g r) = carryDigit (advance s g) r := by
  change pairBits ((carryDigit s r).val.testBit 1 || (digit g r).val.testBit 1)
    ((digit g r).val.testBit 2) = _
  rw [group_bit g r 1 (by decide),group_bit g r 2 (by decide)]
  change pairBits ((pairBits _ _).val.testBit 1 || decide (r∈g.middle)) (decide (r∈g.last)) =
    pairBits (decide (r∈s.next∪g.middle)) (decide (r∈g.last))
  rw [pair_high]
  congr 1
  apply bool_ext
  simp only [Bool.or_eq_true,decide_eq_true_eq,Finset.mem_union]

def rowAt (h : Nat) (target : Rows) (obs : Option Rows) (emptyOnly : Bool) (r : Nat) : RowSpec :=
  ⟨emptyOnly || decide (h≤r),
    if r<h then some (decide (r∈target)) else obs.map (fun exterior => decide (r∈exterior))⟩

def ObservesRows (obs : Option Rows) (actual : Rows) : Prop := obs=none ∨ obs=some actual

theorem allowed_row (h : Nat) (r : Nat) (target : Rows) (obs : Option Rows) (emptyOnly : Bool)
    (s : Boundary) (g : Gp) (fit : Fits (Finset.range h) target s g)
    (observed : ObservesRows obs (emitted (Finset.range h) s g)) :
    Allowed (rowAt h target obs emptyOnly r) (carryDigit s r) (digit g r) := by
  constructor
  · rintro ⟨x,y⟩
    have hx : r ∈ s.now := of_decide_eq_true (by simpa only [carryDigit,pair_low] using x)
    have hy : r ∈ g.first := of_decide_eq_true (by simpa only [group_bit g r 0 (by decide),first_lane] using y)
    exact Finset.disjoint_left.mp fit.1 hx hy
  constructor
  · rintro ⟨x,y⟩
    have hx : r ∈ s.next := of_decide_eq_true (by simpa only [carryDigit,pair_high] using x)
    have hy : r ∈ g.middle := of_decide_eq_true (by simpa only [group_bit g r 1 (by decide),middle_lane] using y)
    exact Finset.disjoint_left.mp fit.2.1 hx hy
  · rw [current_bit]
    by_cases core : r<h
    · right
      change (if r<h then _ else _) = _
      rw [if_pos core]
      congr 1
      apply bool_ext
      rw [decide_eq_true_eq,decide_eq_true_eq,←fit.2.2,Finset.mem_inter]
      exact and_iff_left (Finset.mem_range.mpr core)
    · rcases observed with rfl | rfl
      · left
        simp [rowAt,core]
      · right
        change (if r<h then _ else _) = _
        rw [if_neg core]
        change some (decide (r∈emitted (Finset.range h) s g)) = _
        congr 1
        apply bool_ext
        simp only [decide_eq_true_eq,emitted,Finset.mem_sdiff,Finset.mem_range,core,not_false_eq_true,and_true]

def sample {α : Type} (f : Nat → α) : Nat → Nat → List α
  | 0, _ => []
  | n+1, c => f c :: sample f n (c+1)

def layout (h : Nat) (target : Rows) (obs : Option Rows) (emptyOnly : Bool) : List RowSpec :=
  sample (rowAt h target obs emptyOnly) (h+2) 0

def stateWord (h : Nat) (s : Boundary) : List PairDigit := sample (carryDigit s) (h+2) 0

theorem physical_labels (h n c : Nat) (target : Rows) (obs : Option Rows) (emptyOnly : Bool)
    (s : Boundary) (g : Gp) (fit : Fits (Finset.range h) target s g)
    (observed : ObservesRows obs (emitted (Finset.range h) s g)) :
    Labels (sample (rowAt h target obs emptyOnly) n c) (sample (carryDigit s) n c)
      (sample (digit g) n c) (sample (carryDigit (advance s g)) n c) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih => exact ⟨allowed_row h c target obs emptyOnly s g fit observed,next_digit s g c,ih _⟩

theorem normal_word (h n c : Nat) (target : Rows) (obs : Option Rows) (g : Gp) :
    word (sample (rowAt h target obs false) n c) (sample (digit g) n c) = letters g h n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change (false || decide (h≤c),digit g c) :: _ = (decide (h≤c),digit g c) :: _
    rw [Bool.false_or]
    exact congrArg (List.cons _) (ih (c+1))

theorem empty_digit (r : Nat) : digit emptyGroup r=0 := by
  have emp : rasterRows emptyGroup r=∅ := by
    ext d
    simp [rasterRows,lane,emptyGroup]
  apply Fin.ext
  simp [digit,emp,CapDP.BitTransfer.encode_empty]

theorem empty_word_run (h n c : Nat) (target : Rows) (obs : Option Rows) :
    CapDP.RowMachine.run (word (sample (rowAt h target obs true) n c) (sample (digit emptyGroup) n c)) 1=1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change CapDP.RowMachine.run _ (fastStep (true || decide (h≤c),digit emptyGroup c) 1)=1
    rw [Bool.true_or,empty_digit]
    have edge : fastStep (true,0) 1=1 := by decide
    rw [edge]
    exact ih (c+1)

def modelPool (emptyOnly : Bool) (h : Nat) : List Gp := if emptyOnly then [] else tilesAt h

theorem observed_group_word (h : Nat) (bound : h≤31) (target : Rows) (obs : Option Rows)
    (emptyOnly : Bool) (g : Gp) (hg : g ∈ groups (modelPool emptyOnly h)) :
    accept (word (layout h target obs emptyOnly) (sample (digit g) (h+2) 0))=true := by
  cases emptyOnly with
  | false =>
    rw [layout,normal_word]
    exact group_word_accepted bound hg
  | true =>
    have eq : g=emptyGroup := by simpa [modelPool,groups] using hg
    subst g
    unfold accept layout
    rw [empty_word_run]
    decide

theorem indexed_physical_step (h : Nat) (bound : h≤31) (target : Rows) (obs : Option Rows) (emptyOnly : Bool)
    (child : Children) (dead : ∀ i, child 0 i=0) (contexts : Array Context) (entries : Array Entry)
    (hints : Hints) (pass : allOK child contexts entries hints=true) (ctx idx src dst : Nat)
    (spells : Spells contexts ctx (layout h target obs emptyOnly))
    (root : entries[idx]?=some ⟨ctx,⟨src,dst,0⟩⟩)
    (s : Boundary) (g : Gp) (hg : g∈groups (modelPool emptyOnly h))
    (fit : Fits (Finset.range h) target s g) (observed : ObservesRows obs (emitted (Finset.range h) s g))
    (input : Reads child src (stateWord h s)) :
    Reads child dst (stateWord h (advance s g)) := by
  exact indexed_inclusion child dead contexts entries hints pass _ ctx idx src dst spells root _ _ _
    input (physical_labels h (h+2) 0 target obs emptyOnly s g fit observed)
    (observed_group_word h bound target obs emptyOnly g hg)

inductive Chain (h : Nat) (child : Children) : List Column → List (Option Rows) → Nat → Nat → Prop
  | stop (root : Nat) : Chain h child [] [] root root
  | step {c : Column} {cs : List Column} {o : Option Rows} {os : List (Option Rows)} {src mid dst : Nat}
      (localStep : ∀ (s : Boundary) (g : Gp), g∈groups c.pool → Fits (Finset.range h) c.required s g →
        ObservesRows o (emitted (Finset.range h) s g) → Reads child src (stateWord h s) →
        Reads child mid (stateWord h (advance s g)))
      (rest : Chain h child cs os mid dst) : Chain h child (c::cs) (o::os) src dst

def ObservesTrace : List (Option Rows) → List Rows → Prop
  | [], [] => True
  | o::os, r::rs => ObservesRows o r ∧ ObservesTrace os rs
  | _, _ => False

theorem chain_sound {h : Nat} {child : Children} {cs : List Column} {os : List (Option Rows)}
    {src dst : Nat} (certificate : Chain h child cs os src dst)
    {s finish : Boundary} {trace : List Rows}
    (path : (finish,trace) ∈ evaluate (Finset.range h) cs s) (observed : ObservesTrace os trace)
    (initial : Reads child src (stateWord h s)) : Reads child dst (stateWord h finish) := by
  induction certificate generalizing s finish trace with
  | stop root =>
    have eq : (finish,trace)=(s,[]) := Finset.mem_singleton.mp path
    have term : finish=s := congrArg Prod.fst eq
    simpa only [term] using initial
  | step localStep rest ih =>
    obtain ⟨g,hg,move⟩ := Finset.mem_biUnion.mp path
    obtain ⟨pool,fit⟩ := Finset.mem_filter.mp hg
    obtain ⟨⟨f,tail⟩,nextPath,eq⟩ := Finset.mem_image.mp move
    cases eq
    obtain ⟨here,more⟩ := observed
    exact ih nextPath more (localStep s g pool fit here initial)

theorem dead_root_excludes {h : Nat} {child : Children} (dead : ∀ i, child 0 i=0)
    {cs : List Column} {os : List (Option Rows)} {src : Nat} (certificate : Chain h child cs os src 0)
    {s : Boundary} (initial : Reads child src (stateWord h s)) :
    ¬ ∃ finish trace, (finish,trace) ∈ evaluate (Finset.range h) cs s ∧ ObservesTrace os trace := by
  rintro ⟨f,t,path,obs⟩
  exact dead_rejects child dead _ (chain_sound certificate path obs initial)

end CapDP.PhysicalImage



/-! Connect the charged WCF half-column transfer to actual uncovered lattice cells. -/
namespace CapDP.WeightedPhysical
open CapDP.GeometryTransfer CapDP.RowMachine CapDP.RowGeometry CapDP.SymbolicImage
open CapDP.PhysicalImage CapDP.WeightedImage

def freeRow (h r : Nat) : RowSpec := ⟨decide (h≤r),none⟩

theorem freeLayoutFrom_eq (h n c : Nat) :
    freeLayoutFrom h n c = sample (freeRow h) n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons _) (ih (c+1))

def window (h n c : Nat) (occupied : Rows) : Rows :=
  (Finset.range h).filter (fun r => c≤r ∧ r<c+n ∧ r∉occupied)

theorem window_succ (h n c : Nat) (occupied : Rows) :
    window h (n+1) c occupied =
      if c<h ∧ c∉occupied then insert c (window h n (c+1) occupied)
      else window h n (c+1) occupied := by
  split <;> ext r <;>
    simp only [window,Finset.mem_filter,Finset.mem_range,Finset.mem_insert] <;> grind

theorem window_card (h n c : Nat) (occupied : Rows) :
    (window h (n+1) c occupied).card =
      (if c<h ∧ c∉occupied then 1 else 0) + (window h n (c+1) occupied).card := by
  have outside : c∉window h n (c+1) occupied := by
    intro mem
    have bound := (Finset.mem_filter.mp mem).2.1
    omega
  rw [window_succ]
  split <;> simp_all [Nat.add_comm]

theorem window_full (h : Nat) (occupied : Rows) :
    window h (h+2) 0 occupied = Finset.range h \ occupied := by
  ext r
  simp only [window,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range]
  grind

theorem actual_charge (h r : Nat) (s : Boundary) (g : Gp) :
    charge (freeRow h r) (carryDigit s r) (digit g r) =
      if r<h ∧ r∉s.now∪g.first then 1 else 0 := by
  unfold charge
  rw [current_bit]
  by_cases inside : r<h
  · have ordinary : ¬ h≤r := by omega
    by_cases covered : r∈s.now∪g.first <;> simp [freeRow,ordinary,inside,covered]
  · have flush : h≤r := by omega
    simp [freeRow,flush,inside]

theorem sample_cost (h n c : Nat) (s : Boundary) (g : Gp) :
    cost (sample (freeRow h) n c) (sample (carryDigit s) n c) (sample (digit g) n c) =
      (window h n c (s.now∪g.first)).card := by
  induction n generalizing c with
  | zero =>
    have empty : window h 0 c (s.now∪g.first)=∅ := by
      ext r
      simp only [window,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
      omega
    rw [empty]
    rfl
  | succ n ih =>
    change charge (freeRow h c) (carryDigit s c) (digit g c) +
      cost (sample (freeRow h) n (c+1)) (sample (carryDigit s) n (c+1))
        (sample (digit g) n (c+1)) = _
    rw [actual_charge,ih,window_card]

theorem exact_column_cost (h : Nat) (s : Boundary) (g : Gp) :
    cost (freeLayout h) (stateWord h s) (sample (digit g) (h+2) 0) =
      (Finset.range h \ (s.now∪g.first)).card := by
  rw [freeLayout,freeLayoutFrom_eq,stateWord,sample_cost,window_full]

theorem free_labels (h n c : Nat) (s : Boundary) (g : Gp)
    (lo : Disjoint s.now g.first) (hi : Disjoint s.next g.middle) :
    Labels (sample (freeRow h) n c) (sample (carryDigit s) n c)
      (sample (digit g) n c) (sample (carryDigit (advance s g)) n c) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    have old := allowed_row h c ((s.now∪g.first)∩Finset.range h) none false s g
      ⟨lo,hi,rfl⟩ (Or.inl rfl)
    exact ⟨⟨old.1,old.2.1,Or.inl rfl⟩,next_digit s g c,ih (c+1)⟩

theorem free_word (h n c : Nat) (g : Gp) :
    word (sample (freeRow h) n c) (sample (digit g) n c)=letters g h n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons _) (ih (c+1))

theorem actual_path (h : Nat) (bound : h≤31) (s : Boundary) (g : Gp)
    (hg : g∈groups (tilesAt h)) (lo : Disjoint s.now g.first) (hi : Disjoint s.next g.middle) :
    ImagePath (freeLayout h) 0 (stateWord h s) (sample (digit g) (h+2) 0)
      (stateWord h (advance s g)) := by
  rw [freeLayout,freeLayoutFrom_eq]
  apply (image_characterization ..).mpr
  refine ⟨free_labels h (h+2) 0 s g lo hi,?_⟩
  rw [free_word]
  have accepted := group_word_accepted bound hg
  exact (walk_iff_physical ..).mpr
    ((physicalWalk_iff_evaluate ..).mpr ((accept_iff_geometric_path ..).mp accepted))

theorem actual_direct (h : Nat) (bound : h≤31) (s : Boundary) (g : Gp)
    (hg : g∈groups (tilesAt h)) (lo : Disjoint s.now g.first) (hi : Disjoint s.next g.middle)
    (child : Children) (dead : ∀ i, child 0 i=0) (src dst : Nat)
    (checked : direct child (freeLayout h) ⟨src,dst,0⟩ (Finset.range h \ (s.now∪g.first)).card=true)
    (readable : Reads child src (stateWord h s)) : Reads child dst (stateWord h (advance s g)) :=
  direct_path child dead (actual_path h bound s g hg lo hi) checked
    (exact_column_cost h s g).symm readable

theorem actual_indexed (h : Nat) (bound : h≤31) (s : Boundary) (g : Gp)
    (hg : g∈groups (tilesAt h)) (lo : Disjoint s.now g.first) (hi : Disjoint s.next g.middle)
    (child : Children) (dead : ∀ i, child 0 i=0) (contexts : Array CapDP.IndexedImage.Context)
    (work : Array Work) (hints : CapDP.IndexedImage.Hints)
    (pass : ∀ i<work.size, checkedAt child contexts work hints i=true)
    (ctx idx src dst : Nat) (spelling : CapDP.IndexedImage.Spells contexts ctx (freeLayout h))
    (root : work[idx]?=some ⟨ctx,(Finset.range h \ (s.now∪g.first)).card,⟨src,dst,0⟩⟩)
    (readable : Reads child src (stateWord h s)) : Reads child dst (stateWord h (advance s g)) :=
  indexed_path child dead contexts work hints pass (actual_path h bound s g hg lo hi) spelling root
    (exact_column_cost h s g).symm readable

end CapDP.WeightedPhysical



/-! Certified disjoint join of the two upper half-column frontiers. -/
namespace CapDP.WeightedSeam
open CapDP.GeometryTransfer CapDP.RowMachine CapDP.SymbolicImage CapDP.PhysicalImage
open CapDP.WeightedPhysical

def FitsPair (w e : PairDigit) : Prop :=
  ¬ (w.val.testBit 0=true ∧ e.val.testBit 1=true) ∧
  ¬ (w.val.testBit 1=true ∧ e.val.testBit 0=true)
instance (w e : PairDigit) : Decidable (FitsPair w e) := by
  unfold FitsPair
  infer_instance

def vacancy (measured a b : Bool) : Nat := (measured && !(a || b)).toNat

def seamCharge (measured : Bool) (w e : PairDigit) : Nat :=
  vacancy measured (w.val.testBit 0) (e.val.testBit 1) +
    vacancy measured (w.val.testBit 1) (e.val.testBit 0)

inductive SeamPath : List Bool → List PairDigit → List PairDigit → Nat → Prop
  | done : SeamPath [] [] [] 0
  | step {m : Bool} {ms : List Bool} {w e : PairDigit} {ws es : List PairDigit} {n : Nat}
      (clear : FitsPair w e) (tail : SeamPath ms ws es n) :
      SeamPath (m::ms) (w::ws) (e::es) (seamCharge m w e+n)

/-- A negative certificate that two accepted root languages contain no
collision-free pair whose two common columns incur precisely this charge. -/
def excluded (child : Children) : List Bool → Nat → Nat → Nat → Bool
  | [], a, b, rem => decide (a≠1 ∨ b≠1 ∨ rem≠0)
  | m::ms, a, b, rem =>
    if a=0 ∨ b=0 then true else
      (List.finRange 4).all fun w => (List.finRange 4).all fun e =>
        if FitsPair w e ∧ seamCharge m w e≤rem then
          excluded child ms (child a w) (child b e) (rem-seamCharge m w e)
        else true

theorem excludes_path (child : Children) (dead : ∀ i, child 0 i=0)
    {ms : List Bool} {ws es : List PairDigit} {n : Nat} (path : SeamPath ms ws es n)
    {a b : Nat} (check : excluded child ms a b n=true)
    (west : Reads child a ws) (east : Reads child b es) : False := by
  induction path generalizing a b with
  | done =>
    change decide (a≠1 ∨ b≠1 ∨ (0 : Nat)≠0)=true at check
    rcases of_decide_eq_true check with hw | he | hz
    · exact hw west
    · exact he east
    · exact hz rfl
  | @step m ms w e ws es n clear tail ih =>
    by_cases bad : a=0 ∨ b=0
    · rcases bad with rfl|rfl
      · exact dead_rejects child dead _ west
      · exact dead_rejects child dead _ east
    · simp only [excluded,if_neg bad] at check
      have westRow := List.all_eq_true.mp check w (List.mem_finRange w)
      have eastRow := List.all_eq_true.mp westRow e (List.mem_finRange e)
      have allowed : FitsPair w e ∧ seamCharge m w e≤seamCharge m w e+n := ⟨clear,by omega⟩
      have rem : seamCharge m w e+n-seamCharge m w e=n := by omega
      simp only [if_pos allowed,rem] at eastRow
      exact ih eastRow west east

theorem physical_pair (w e : Boundary) (left : Disjoint w.now e.next)
    (right : Disjoint w.next e.now) (r : Nat) :
    FitsPair (carryDigit w r) (carryDigit e r) := by
  simp only [FitsPair,carryDigit,pair_low,pair_high,decide_eq_true_eq]
  exact ⟨fun p => Finset.disjoint_left.mp left p.1 p.2,fun p => Finset.disjoint_left.mp right p.1 p.2⟩

theorem one_vacancy (h r : Nat) (a b : Rows) :
    vacancy (decide (r<h)) (decide (r∈a)) (decide (r∈b)) =
      if r<h ∧ r∉a∪b then 1 else 0 := by
  by_cases measured : r<h <;> by_cases x : r∈a <;> by_cases y : r∈b <;>
    simp [vacancy,measured,x,y]

theorem actual_seam_charge (h r : Nat) (w e : Boundary) :
    seamCharge (decide (r<h)) (carryDigit w r) (carryDigit e r) =
      (if r<h ∧ r∉w.now∪e.next then 1 else 0) +
      (if r<h ∧ r∉w.next∪e.now then 1 else 0) := by
  simp only [seamCharge,carryDigit,pair_low,pair_high,one_vacancy]

theorem sample_path (h n c : Nat) (w e : Boundary) (left : Disjoint w.now e.next)
    (right : Disjoint w.next e.now) :
    SeamPath (sample (fun r => decide (r<h)) n c)
      (sample (carryDigit w) n c) (sample (carryDigit e) n c)
      ((window h n c (w.now∪e.next)).card + (window h n c (w.next∪e.now)).card) := by
  induction n generalizing c with
  | zero =>
    have empty (s : Rows) : window h 0 c s=∅ := by
      ext r
      simp only [window,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
      omega
    rw [empty,empty]
    exact SeamPath.done
  | succ n ih =>
    have total : (window h (n+1) c (w.now∪e.next)).card + (window h (n+1) c (w.next∪e.now)).card =
      seamCharge (decide (c<h)) (carryDigit w c) (carryDigit e c) +
      ((window h n (c+1) (w.now∪e.next)).card + (window h n (c+1) (w.next∪e.now)).card) := by
        rw [window_card,window_card,actual_seam_charge]
        omega
    rw [total]
    exact SeamPath.step (physical_pair _ _ left right c) (ih (c+1))

def seamLayout (h : Nat) := sample (fun r => decide (r<h)) (h+2) 0

def vacancies (h : Nat) (w e : Boundary) : Nat :=
  (Finset.range h \ (w.now∪e.next)).card + (Finset.range h \ (w.next∪e.now)).card

theorem actual_excludes (h : Nat) (w e : Boundary) (left : Disjoint w.now e.next)
    (right : Disjoint w.next e.now) (child : Children) (dead : ∀ i, child 0 i=0)
    (a b : Nat) (west : Reads child a (stateWord h w)) (east : Reads child b (stateWord h e))
    (certificate : excluded child (seamLayout h) a b (vacancies h w e)=true) : False := by
  have physical := sample_path h (h+2) 0 w e left right
  rw [window_full,window_full] at physical
  exact excludes_path child dead physical certificate west east

end CapDP.WeightedSeam



/-! Split the original placement anchors into the two physical upper half-column schedules. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerPhysical (absCol absAnchor absArm world width chart chart_packing mem_chart)
open CapDP.SymbolicImage CapDP.PhysicalImage CapDP.WeightedPhysical

abbrev family (F : Family) (rev : Bool) := chart F 0 (width rev) rev
abbrev validSide {F : Family} (valid : IsPacking 33 F) (rev : Bool) :=
  chart_packing valid 0 (width rev) rev

noncomputable abbrev grp {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :=
  actualGroup (validSide valid rev) 16 c

noncomputable abbrev lag {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c n : Nat) :=
  aged (validSide valid rev) 16 c n

noncomputable def state {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) : Boundary :=
  pending (lag valid rev c 2) (lag valid rev c 1)

def localHoles (F : Family) (rev : Bool) (c : Nat) : Rows :=
  (Finset.range 16).filter fun r => (r,absCol rev c) ∈ holes 33 F

def costFrom (F : Family) (rev : Bool) : Nat → Nat → Nat :=
  CapDP.LowerPhysical.countFrom (fun c => (localHoles F false c).card) rev

theorem cost_succ (F : Family) (rev : Bool) (n c : Nat) :
    costFrom F rev (n+1) c=(localHoles F rev c).card+costFrom F rev n (c+1) := rfl

theorem emptyMask (F : Family) (r c : Nat) : r∉actualMask F 0 c := by
  intro hit
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ((mem_actualMask ..).mp hit).1
  obtain ⟨g,hg,_,_⟩ := (mem_poolCover ..).mp hj
  obtain ⟨row,impossible,_,_,_⟩ := legal_origin hg
  omega

theorem split_covered {F : Family} (valid : IsPacking 33 F) (r c : Nat) (hc : c<33) :
    (r,c)∈covered F ↔ (r,c)∈covered (family F false) ∨ (r,32-c)∈covered (family F true) := by
  have st := CapDP.LowerPhysical.registered_split valid 0 r c hc
  simpa only [Nat.zero_add,emptyMask,false_or] using st

theorem bound_column {F : Family} {rev : Bool} {r c : Nat}
    (h : (r,c)∈covered (family F rev)) : c<width rev+2 := by
  obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp h
  obtain ⟨t,chosen,rfl⟩ := (mem_chart ..).mp hs
  have hw := chosen.2.1
  have bd := (mem_shape (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val)
    (b:=t.2.2.2.val) (by omega) (by omega)).mp hp
  omega

theorem physical_column {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r c : Nat)
    (hc : c<width rev) : (r,absCol rev c)∈covered F ↔ (r,c)∈covered (family F rev) := by
  cases rev
  · have cc : c<16 := hc
    have rel := split_covered valid r c (by omega)
    have no : (r,32-c)∉covered (family F true) := by
      intro h
      have lim := bound_column h
      change 32-c<15+2 at lim
      omega
    simpa only [absCol,Bool.false_eq_true,↓reduceIte,no,or_false] using rel
  · have cc : c<15 := hc
    have undo : 32-(32-c)=c := by omega
    have rel := split_covered valid r (32-c) (by omega)
    have no : (r,32-c)∉covered (family F false) := by
      intro h
      have lim := bound_column h
      change 32-c<16+2 at lim
      omega
    simpa only [absCol,↓reduceIte,no,false_or,undo] using rel

theorem lag_zero {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    lag valid rev c 0 = grp valid rev c := by simp [lag,grp,aged]

theorem lag_succ_one {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    lag valid rev (c+1) 1 = grp valid rev c := by simp [lag,grp,aged]

theorem lag_succ_two {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    lag valid rev (c+1) 2 = lag valid rev c 1 := by
  by_cases h : 1 ≤ c
  · simp only [lag,aged,if_pos h,if_pos (show 2 ≤ c+1 by omega),show c+1-2=c-1 by omega]
  · simp only [lag,aged,if_neg h,if_neg (show ¬2 ≤ c+1 by omega)]

theorem grp_in {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c<width rev) : grp valid rev c ∈ groups (tilesAt 16) := by
  have hw : width rev ≤ 16 := by cases rev <;> decide
  have pick := selected_mem (chosen_selection (validSide valid rev) 16 c)
  simpa only [grp,actualGroup,columnTiles,if_pos (show c+3 ≤ 33 by omega)] using pick

theorem step_state {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    advance (state valid rev c) (grp valid rev c)=state valid rev (c+1) := by
  unfold state
  rw [lag_succ_one,lag_succ_two,advance_pending]

theorem start_state {F : Family} (valid : IsPacking 33 F) (rev : Bool) :
    state valid rev 0=pending emptyGroup emptyGroup := by simp [state,lag,aged]

theorem group_clear {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    Disjoint (state valid rev c).now (grp valid rev c).first ∧
    Disjoint (state valid rev c).next (grp valid rev c).middle := by
  have fit := (fits_pending ..).mpr (actual_fit (validSide valid rev) 16 c)
  exact ⟨fit.1,fit.2.1⟩

theorem registered_charge {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c<width rev) :
    Finset.range 16 \ ((state valid rev c).now ∪ (grp valid rev c).first) = localHoles F rev c := by
  ext r
  by_cases small : r<16
  · have hw : width rev ≤ 16 := by cases rev <;> decide
    have colBound : absCol rev c<33 := by cases rev <;> simp [absCol] <;> omega
    have on : (r,absCol rev c)∈board 33 := mem_board.mpr ⟨by omega,colBound⟩
    have ages := core_ages (validSide valid rev) 16 c r small
    change _ ↔ r∈(lag valid rev c 2).last ∨ r∈(lag valid rev c 1).middle ∨
      r∈(lag valid rev c 0).first at ages
    rw [lag_zero] at ages
    have physical := physical_column valid rev r c hc
    simp only [Finset.mem_sdiff,Finset.mem_range,small,true_and,Finset.mem_union,state,pending,
      localHoles,Finset.mem_filter,holes,on] at *
    tauto
  · simp [localHoles,small]

end CapDP.UpperChart



/-! Exact endpoints of the western and reflected eastern halves of the upper cap. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerPhysical (absCol absAnchor absArm width world chart mem_chart)
open CapDP.WeightedSeam

theorem group_stops {F : Family} (valid : IsPacking 33 F) (rev : Bool) {c : Nat}
    (beyond : width rev ≤ c) (d : Nat) (hd : d<3) (r : Nat) :
    r ∉ lane (grp valid rev c) d := by
  intro hit
  have hs := (mem_stamp_lane c _ r d hd).mpr hit
  rw [actualGroup_stamp] at hs
  obtain ⟨g,legal,hF,_⟩ := (mem_poolCover ..).mp hs
  obtain ⟨i,_,a,b,rfl⟩ := legal_origin legal
  rw [stamp_tile] at hF
  obtain ⟨t,chosen,eq⟩ := (mem_chart ..).mp hF
  have id := anchor_orient_injective (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val)
    (b:=t.2.2.2.val) (by omega) (by omega) (bit_le a) (bit_le b) eq
  have bound := chosen.2.1
  omega

noncomputable abbrev finish {F : Family} (valid : IsPacking 33 F) (rev : Bool) :=
  state valid rev (width rev)

theorem upper_by_lag {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r c : Nat) :
    (r,c)∈upperCovered (family F rev) 16 ↔ r∈(lag valid rev c 2).last ∨
      r∈(lag valid rev c 1).middle ∨ r∈(grp valid rev c).first := by
  have h := upper_ages (validSide valid rev) 16 c r
  change _ ↔ _ ∨ _ ∨ r∈(lag valid rev c 0).first at h
  rwa [lag_zero] at h

theorem endpoint_first {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r : Nat) :
    r ∈ (finish valid rev).now ↔ (r,width rev) ∈ upperCovered (family F rev) 16 := by
  have h := upper_by_lag valid rev r (width rev)
  have no := group_stops valid rev (le_refl _) 0 (by decide) r
  change r ∉ (grp valid rev (width rev)).first at no
  change r ∈ (lag valid rev (width rev) 2).last ∪ (lag valid rev (width rev) 1).middle ↔ _
  rw [Finset.mem_union]
  tauto

theorem endpoint_second {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r : Nat) :
    r ∈ (finish valid rev).next ↔ (r,width rev+1) ∈ upperCovered (family F rev) 16 := by
  have h := upper_by_lag valid rev r (width rev+1)
  rw [lag_succ_two,lag_succ_one] at h
  have z := group_stops valid rev (show width rev≤width rev+1 by omega) 0 (by decide) r
  have m := group_stops valid rev (le_refl _) 1 (by decide) r
  change r∉(grp valid rev (width rev+1)).first at z
  change r∉(grp valid rev (width rev)).middle at m
  change r∈(lag valid rev (width rev) 1).last ↔ _
  tauto

theorem core_cover {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r c : Nat) (hr : r<16) :
    (r,c)∈upperCovered (family F rev) 16 ↔ (r,c)∈covered (family F rev) :=
  (upper_ages (validSide valid rev) 16 c r).trans (core_ages (validSide valid rev) 16 c r hr).symm

theorem opposite_disjoint {F : Family} (valid : IsPacking 33 F) {r c : Nat}
    (hc : c < 33) (left : (r,c) ∈ covered (family F false))
    (right : (r,32-c) ∈ covered (family F true)) : False := by
  obtain ⟨s,hs,ps⟩ := Finset.mem_biUnion.mp left
  obtain ⟨t,ht,pt⟩ := Finset.mem_biUnion.mp right
  obtain ⟨l,hl,rfl⟩ := (mem_chart ..).mp hs
  obtain ⟨u,hu,rfl⟩ := (mem_chart ..).mp ht
  have le := CapDP.LowerPhysical.shape_image 0 false l.1.val l.2.1.val l.2.2.1.val l.2.2.2.val
    (by omega) (by omega) (by omega)
  have re := CapDP.LowerPhysical.shape_image 0 true u.1.val u.2.1.val u.2.2.1.val u.2.2.2.val
    (by omega) (by omega) (by omega)
  have ne : (slotShape l).image (world 0 false) ≠ (slotShape u).image (world 0 true) := by
    intro eq
    unfold slotShape at eq
    rw [le,re] at eq
    have jl : l.2.1.val < 16 := hl.2.1
    have jr : u.2.1.val < 15 := hu.2.1
    have cols := (anchor_orient_injective (by omega) (by change l.2.2.2.val≤1; omega)
      (by omega) (by change 1-u.2.2.2.val≤1; omega) eq).2.1
    change l.2.1.val=30-u.2.1.val at cols
    omega
  have lp : (0+r,c) ∈ (slotShape l).image (world 0 false) := Finset.mem_image.mpr ⟨_,ps,rfl⟩
  have rp : (0+r,c) ∈ (slotShape u).image (world 0 true) := by
    refine Finset.mem_image.mpr ⟨_,pt,?_⟩
    change (0+r,32-(32-c))=(0+r,c)
    rw [show 32-(32-c)=c by omega]
  exact Finset.disjoint_left.mp (valid.2 hl.2.2 hu.2.2 ne) lp rp

theorem physical_clear {F : Family} (valid : IsPacking 33 F) :
    Disjoint (finish valid false).now (finish valid true).next ∧
      Disjoint (finish valid false).next (finish valid true).now := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro r west east
    exact opposite_disjoint valid (c:=16) (by decide)
      (CapDP.LowerPhysical.upper_subset _ _ ((endpoint_first ..).mp west))
      (CapDP.LowerPhysical.upper_subset _ _ ((endpoint_second ..).mp east))
  · apply Finset.disjoint_left.mpr
    intro r west east
    exact opposite_disjoint valid (c:=17) (by decide)
      (CapDP.LowerPhysical.upper_subset _ _ ((endpoint_second ..).mp west))
      (CapDP.LowerPhysical.upper_subset _ _ ((endpoint_first ..).mp east))

theorem seam_rows {F : Family} (valid : IsPacking 33 F) :
    Finset.range 16 \ ((finish valid false).now∪(finish valid true).next) = localHoles F false 16 ∧
    Finset.range 16 \ ((finish valid false).next∪(finish valid true).now) = localHoles F false 17 := by
  constructor
  · ext r
    by_cases hr : r<16
    · have on : (r,16)∈board 33 := mem_board.mpr ⟨by omega,by decide⟩
      have joint := split_covered valid r 16 (by decide)
      have w := (endpoint_first valid false r).trans (core_cover valid false r _ hr)
      have e := (endpoint_second valid true r).trans (core_cover valid true r _ hr)
      change r∈(finish valid false).now ↔ (r,16)∈covered (family F false) at w
      change r∈(finish valid true).next ↔ (r,16)∈covered (family F true) at e
      change _ ↔ (r,16)∈covered (family F false) ∨ (r,16)∈covered (family F true) at joint
      simp only [Finset.mem_sdiff,Finset.mem_range,hr,true_and,Finset.mem_union,localHoles,
        Finset.mem_filter,holes,absCol,Bool.false_eq_true,↓reduceIte,on]
      tauto
    · simp [localHoles,hr]
  · ext r
    by_cases hr : r<16
    · have on : (r,17)∈board 33 := mem_board.mpr ⟨by omega,by decide⟩
      have joint := split_covered valid r 17 (by decide)
      have w := (endpoint_second valid false r).trans (core_cover valid false r _ hr)
      have e := (endpoint_first valid true r).trans (core_cover valid true r _ hr)
      change r∈(finish valid false).next ↔ (r,17)∈covered (family F false) at w
      change r∈(finish valid true).now ↔ (r,15)∈covered (family F true) at e
      change _ ↔ (r,17)∈covered (family F false) ∨ (r,15)∈covered (family F true) at joint
      simp only [Finset.mem_sdiff,Finset.mem_range,hr,true_and,Finset.mem_union,localHoles,
        Finset.mem_filter,holes,absCol,Bool.false_eq_true,↓reduceIte,on]
      tauto
    · simp [localHoles,hr]

theorem seam_card {F : Family} (valid : IsPacking 33 F) :
    vacancies 16 (finish valid false) (finish valid true) =
      (localHoles F false 16).card+(localHoles F false 17).card := by
  rw [vacancies,(seam_rows valid).1,(seam_rows valid).2]

end CapDP.UpperChart



/-! A height-16 weighted envelope with two holes allowed per measured half
implies the unconditional five-hole bound for the original upper cap. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.RowMachine CapDP.SymbolicImage CapDP.PhysicalImage
open CapDP.WeightedImage CapDP.WeightedPhysical CapDP.WeightedSeam
open CapDP.LowerPhysical (absCol width)

def topHoles (F : Family) : Tile := (holes 33 F).filter (fun p => p.1<16)
def columnPoints (F : Family) (c : Nat) : Tile :=
  (localHoles F false c).image (fun r => (r,c))

theorem mem_columnPoints (F : Family) (r c j : Nat) :
    (r,j) ∈ columnPoints F c ↔ (r,j) ∈ topHoles F ∧ c=j := by
  constructor
  · intro hit
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hit
    have er : u=r := congrArg Prod.fst eq
    have ec : c=j := congrArg Prod.snd eq
    subst u
    subst j
    obtain ⟨row,hole⟩ := Finset.mem_filter.mp hu
    exact ⟨Finset.mem_filter.mpr ⟨hole,Finset.mem_range.mp row⟩,rfl⟩
  · rintro ⟨hp,rfl⟩
    obtain ⟨hole,hr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,hole⟩,rfl⟩

theorem top_count (F : Family) :
    (topHoles F).card=∑ c ∈ Finset.range 33, (localHoles F false c).card := by
  have cover : (Finset.range 33).biUnion (columnPoints F) = topHoles F := by
    ext p
    obtain ⟨r,c⟩ := p
    constructor
    · intro h
      obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp h
      exact ((mem_columnPoints ..).mp hit).1
    · intro h
      have hc := (mem_board.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2
      exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_range.mpr hc,(mem_columnPoints ..).mpr ⟨h,rfl⟩⟩
  rw [←cover]
  have dj : ((Finset.range 33 : Finset Nat) : Set Nat).PairwiseDisjoint (columnPoints F) := by
    intro c _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨r,v⟩ x y
    exact ne (((mem_columnPoints F r c v).mp x).2.trans ((mem_columnPoints F r j v).mp y).2.symm)
  rw [Finset.card_biUnion dj]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.card_image_of_injective
  intro r t eq
  exact congrArg Prod.fst eq

theorem ledger {F : Family} (valid : IsPacking 33 F) :
    costFrom F false 16 0 + costFrom F true 15 0 +
      vacancies 16 (finish valid false) (finish valid true)=(topHoles F).card := by
  rw [seam_card,top_count]
  exact CapDP.LowerPhysical.account _

def Inclusion (child : Children) (src dst charge : Nat) : Prop :=
  ∀ (ins outs : List PairDigit) (gs : List Digit),
    ImagePath (freeLayout 16) 0 ins gs outs → cost (freeLayout 16) ins gs=charge →
    Reads child src ins → Reads child dst outs

theorem direct_inclusion (child : Children) (dead : ∀ i, child 0 i=0) (src dst charge : Nat)
    (checked : direct child (freeLayout 16) ⟨src,dst,0⟩ charge=true) : Inclusion child src dst charge := by
  intro ins outs gs path eq input
  exact direct_path child dead path checked eq.symm input

theorem indexed_inclusion (child : Children) (dead : ∀ i, child 0 i=0)
    (contexts : Array CapDP.IndexedImage.Context) (work : Array Work) (hints : CapDP.IndexedImage.Hints)
    (pass : ∀ i<work.size, checkedAt child contexts work hints i=true) (ctx idx src dst charge : Nat)
    (spell : CapDP.IndexedImage.Spells contexts ctx (freeLayout 16))
    (root : work[idx]?=some ⟨ctx,charge,⟨src,dst,0⟩⟩) : Inclusion child src dst charge := by
  intro ins outs gs path eq input
  exact CapDP.WeightedImage.indexed_path child dead contexts work hints pass path spell root eq.symm input

structure Envelope where
  child : Children
  dead : ∀ i, child 0 i=0
  root : Nat → Nat → Nat
  initial : Reads child (root 0 0) (stateWord 16 (pending emptyGroup emptyGroup))
  layer : ∀ (j used extra : Nat), j<16 → used+extra≤2 →
    Inclusion child (root j used) (root (j+1) (used+extra)) extra
  low : ∀ (rev : Bool) (b : Nat), b<2 → root (width rev) b=0
  seam : excluded child (seamLayout 16) (root 16 2) (root 15 2) 0=true

theorem follow {F : Family} (valid : IsPacking 33 F) (cert : Envelope) (rev : Bool) (n c paid : Nat)
    (scope : c+n≤width rev) (budget : paid+costFrom F rev n c≤2)
    (input : Reads cert.child (cert.root c paid) (stateWord 16 (state valid rev c))) :
    Reads cert.child (cert.root (c+n) (paid+costFrom F rev n c)) (stateWord 16 (state valid rev (c+n))) := by
  induction n generalizing c paid with
  | zero => simpa only [costFrom,CapDP.LowerPhysical.countFrom,Nat.add_zero] using input
  | succ n ih =>
    have hc : c<width rev := by omega
    have hw : width rev≤16 := by cases rev <;> decide
    have enough := budget
    rw [cost_succ] at enough
    let fee := (localHoles F rev c).card
    have feeBound : paid+fee≤2 := by dsimp [fee]; omega
    have path := actual_path 16 (by decide) (state valid rev c) (grp valid rev c) (grp_in valid rev c hc)
      (group_clear valid rev c).1 (group_clear valid rev c).2
    have realCost := exact_column_cost 16 (state valid rev c) (grp valid rev c)
    rw [registered_charge valid rev c hc] at realCost
    have moved := cert.layer c paid fee (by omega) feeBound _ _ _ path realCost input
    rw [step_state valid rev c] at moved
    have rest := ih (c+1) (paid+fee) (by omega) (by dsimp [fee]; omega) moved
    have ep : c+1+n=c+(n+1) := by omega
    have total : paid+fee+costFrom F rev n (c+1)=paid+costFrom F rev (n+1) c := by
      rw [cost_succ]
      dsimp [fee]
      omega
    rwa [ep,total] at rest

theorem end_readable {F : Family} (valid : IsPacking 33 F) (cert : Envelope) (rev : Bool)
    (bound : costFrom F rev (width rev) 0≤2) :
    Reads cert.child (cert.root (width rev) (costFrom F rev (width rev) 0)) (stateWord 16 (finish valid rev)) := by
  have input : Reads cert.child (cert.root 0 0) (stateWord 16 (state valid rev 0)) := by
    rw [start_state]
    exact cert.initial
  have result := follow valid cert rev (width rev) 0 0 (by omega) (by omega) input
  simpa only [Nat.zero_add] using result

theorem two_per_half {F : Family} (valid : IsPacking 33 F) (cert : Envelope) (rev : Bool) :
    2≤costFrom F rev (width rev) 0 := by
  by_contra! small
  have read := end_readable valid cert rev (by omega)
  rw [cert.low rev _ small] at read
  exact dead_rejects cert.child cert.dead _ read

/-- The certificate concerns only the three open transfers, the actual
packing is arbitrary and may place tiles across either measured seam column. -/
theorem top_at_least_five (cert : Envelope) {F : Family} (valid : IsPacking 33 F) :
    5≤((holes 33 F).filter (fun p => p.1<16)).card := by
  change 5≤(topHoles F).card
  have account := ledger valid
  have west := two_per_half valid cert false
  have east := two_per_half valid cert true
  change 2≤costFrom F false 16 0 at west
  change 2≤costFrom F true 15 0 at east
  by_contra! small
  have westEq : costFrom F false 16 0=2 := by omega
  have eastEq : costFrom F true 15 0=2 := by omega
  have seamEq : vacancies 16 (finish valid false) (finish valid true)=0 := by omega
  have wr := end_readable valid cert false (by change costFrom F false 16 0≤2; omega)
  have er := end_readable valid cert true (by change costFrom F true 15 0≤2; omega)
  change Reads cert.child (cert.root 16 (costFrom F false 16 0)) _ at wr
  change Reads cert.child (cert.root 15 (costFrom F true 15 0)) _ at er
  rw [westEq] at wr
  rw [eastEq] at er
  have ok := cert.seam
  rw [←seamEq] at ok
  exact actual_excludes 16 _ _ (physical_clear valid).1 (physical_clear valid).2
    cert.child cert.dead _ _ wr er ok

end CapDP.UpperChart



/-! Recovery of every upper overhang cell from the two physical half histories. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerPhysical (absCol absAnchor absArm world width chart)

theorem upper_witness (F : Family) (h : Nat) (p : Cell) :
    p∈upperCovered F h ↔ ∃ i j a b : Nat, i<h ∧ j<31 ∧ a≤1 ∧ b≤1 ∧
      vCells i j a b∈F ∧ p∈vCells i j a b := by
  constructor
  · intro hit
    obtain ⟨j,hj,part⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨g,legal,chosen,cell⟩ := (mem_poolCover ..).mp part
    obtain ⟨i,hi,a,b,rfl⟩ := legal_origin legal
    rw [stamp_tile] at chosen cell
    exact ⟨i,j,bitValue a,bitValue b,hi,Finset.mem_range.mp hj,bit_le a,bit_le b,chosen,cell⟩
  · rintro ⟨i,j,a,b,hi,hj,ha,hb,tile,cell⟩
    exact CapDP.LowerPhysical.shape_in_upper hi (by omega) ha hb tile cell

theorem chart_upper_image {F : Family} {rev : Bool} {r c : Nat}
    (hit : (r,c)∈upperCovered (family F rev) 16) :
    (r,absCol rev c)∈upperCovered F 16 := by
  obtain ⟨i,j,a,b,hi,hj,ha,hb,chosen,cell⟩ := (upper_witness ..).mp hit
  have original := CapDP.LowerPhysical.chart_tile_image chosen
  have eq := CapDP.LowerPhysical.shape_image 0 rev i j a b (by omega) ha hb
  have pt : world 0 rev (r,c)∈(vCells i j a b).image (world 0 rev) :=
    Finset.mem_image.mpr ⟨_,cell,rfl⟩
  rw [eq] at original pt
  have col : absAnchor rev j<31 := by cases rev <;> simp [absAnchor] <;> omega
  have arm : absArm rev b≤1 := by cases rev <;> simp [absArm] <;> omega
  apply (upper_witness ..).mpr
  refine ⟨i,absAnchor rev j,a,absArm rev b,hi,col,ha,arm,?_,?_⟩
  · simpa only [Nat.zero_add] using original
  · simpa only [world,Nat.zero_add] using pt

theorem split_upper (F : Family) (r c : Nat) (hc : c<33) :
    (r,c)∈upperCovered F 16 ↔ (r,c)∈upperCovered (family F false) 16 ∨
      (r,32-c)∈upperCovered (family F true) 16 := by
  constructor
  · intro hit
    obtain ⟨i,j,a,b,hi,hj,ha,hb,chosen,point⟩ := (upper_witness ..).mp hit
    by_cases left : j<16
    · left
      have mapped : vCells i j a b∈family F false := by
        apply CapDP.LowerPhysical.chart_tile (by omega) hj left ha hb
        simpa only [Nat.zero_add,absAnchor,absArm,Bool.false_eq_true,↓reduceIte] using chosen
      exact CapDP.LowerPhysical.shape_in_upper hi (by omega) ha hb mapped point
    · right
      have arm : 1-b≤1 := by omega
      have mapped : vCells i (30-j) a (1-b)∈family F true := by
        apply CapDP.LowerPhysical.chart_tile (by omega) (by omega) (by omega) ha arm
        simpa only [Nat.zero_add,absAnchor,absArm,↓reduceIte,show 30-(30-j)=j by omega,
          show 1-(1-b)=b by omega] using chosen
      apply CapDP.LowerPhysical.shape_in_upper hi (by omega) ha arm mapped
      have bounds := (mem_shape ha hb).mp point
      apply (mem_shape ha arm).mpr
      omega
  · rintro (west|east)
    · exact chart_upper_image west
    · have hit := chart_upper_image east
      simpa only [absCol,↓reduceIte,show 32-(32-c)=c by omega] using hit

theorem half_upper (F : Family) (rev : Bool) (r c : Nat) (hc : c<width rev) :
    (r,c)∈upperCovered (family F rev) 16 ↔ (r,absCol rev c)∈upperCovered F 16 := by
  constructor
  · exact chart_upper_image
  · intro hit
    cases rev
    · have cc : c<16 := hc
      rcases (split_upper F r c (by omega)).mp hit with west|east
      · exact west
      · have lim := bound_column (CapDP.LowerPhysical.upper_subset _ _ east)
        change 32-c<15+2 at lim
        omega
    · have cc : c<15 := hc
      rcases (split_upper F r (32-c) (by omega)).mp hit with west|east
      · have lim := bound_column (CapDP.LowerPhysical.upper_subset _ _ west)
        change 32-c<16+2 at lim
        omega
      · simpa only [show 32-(32-c)=c by omega] using east

theorem registered_spill {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c<width rev) :
    emitted (Finset.range 16) (state valid rev c) (grp valid rev c) =
      actualMask F 16 (absCol rev c) := by
  have h := emitted_eq_actualMask (validSide valid rev) 16 c
  change emitted (Finset.range 16) (state valid rev c) (grp valid rev c) =
    actualMask (family F rev) 16 c at h
  rw [h]
  ext r
  rw [mem_actualMask,mem_actualMask,half_upper F rev r c hc]

theorem seam_spill {F : Family} (valid : IsPacking 33 F) :
    ((finish valid false).now∪(finish valid true).next) \ Finset.range 16 = actualMask F 16 16 ∧
    ((finish valid false).next∪(finish valid true).now) \ Finset.range 16 = actualMask F 16 17 := by
  constructor
  · ext r
    rw [Finset.mem_sdiff,Finset.mem_union,endpoint_first,endpoint_second,mem_actualMask,
      Finset.mem_range,not_lt]
    exact and_congr (split_upper F r 16 (by decide)).symm Iff.rfl
  · ext r
    rw [Finset.mem_sdiff,Finset.mem_union,endpoint_second,endpoint_first,mem_actualMask,
      Finset.mem_range,not_lt]
    exact and_congr (split_upper F r 17 (by decide)).symm Iff.rfl

end CapDP.UpperChart



/-! Physical column records for an upper cap, including all holes and spill rows. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerPhysical (absCol width)
open CapDP.WeightedSeam

structure Observation where
  holes : Rows
  spill : Rows

def observe (s : Boundary) (g : CapDP.GeometryTransfer.Group) : Observation :=
  ⟨Finset.range 16 \ (s.now∪g.first),emitted (Finset.range 16) s g⟩

inductive HalfHistory : Boundary → List Observation → Boundary → Prop
  | done (s : Boundary) : HalfHistory s [] s
  | step {s last : Boundary} {g : CapDP.GeometryTransfer.Group} {tail : List Observation}
      (pool : g∈groups (tilesAt 16)) (lo : Disjoint s.now g.first) (hi : Disjoint s.next g.middle)
      (more : HalfHistory (advance s g) tail last) : HalfHistory s (observe s g::tail) last

def observations (F : Family) (rev : Bool) : Nat → Nat → List Observation
  | 0, _ => []
  | n+1, c => ⟨localHoles F rev c,actualMask F 16 (absCol rev c)⟩ :: observations F rev n (c+1)

def historyCost : List Observation → Nat
  | [] => 0
  | r::rs => r.holes.card + historyCost rs

theorem observed_cost (F : Family) (rev : Bool) (n c : Nat) :
    historyCost (observations F rev n c)=costFrom F rev n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [observations,historyCost,cost_succ,ih]

theorem recorded_column {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) (hc : c<width rev) :
    observe (state valid rev c) (grp valid rev c) =
      ⟨localHoles F rev c,actualMask F 16 (absCol rev c)⟩ := by
  unfold observe
  rw [registered_charge valid rev c hc,registered_spill valid rev c hc]

theorem recorded_walk {F : Family} (valid : IsPacking 33 F) (rev : Bool) (n c : Nat)
    (scope : c+n≤width rev) :
    HalfHistory (state valid rev c) (observations F rev n c) (state valid rev (c+n)) := by
  induction n generalizing c with
  | zero => exact HalfHistory.done _
  | succ n ih =>
    have hc : c<width rev := by omega
    have rest := ih (c+1) (by omega)
    rw [←step_state valid rev c,show c+1+n=c+(n+1) by omega] at rest
    rw [observations,←recorded_column valid rev c hc]
    exact HalfHistory.step (grp_in valid rev c hc) (group_clear valid rev c).1 (group_clear valid rev c).2 rest

theorem recorded_half {F : Family} (valid : IsPacking 33 F) (rev : Bool) :
    HalfHistory (pending emptyGroup emptyGroup) (observations F rev (width rev) 0) (finish valid rev) := by
  have h := recorded_walk valid rev (width rev) 0 (by omega)
  simpa only [start_state,Nat.zero_add] using h

def westCost (F : Family) : Nat := historyCost (observations F false 16 0)
def eastCost (F : Family) : Nat := historyCost (observations F true 15 0)
def seamCost (F : Family) : Nat := (localHoles F false 16).card+(localHoles F false 17).card

theorem history_ledger {F : Family} (valid : IsPacking 33 F) :
    westCost F+eastCost F+seamCost F = (topHoles F).card := by
  unfold westCost eastCost seamCost
  rw [observed_cost,observed_cost,←seam_card valid]
  exact ledger valid

def Five (w e s : Nat) : Prop :=
  (w=2 ∧ e=2 ∧ s=1) ∨ (w=2 ∧ e=3 ∧ s=0) ∨ (w=3 ∧ e=2 ∧ s=0)

def Six (w e s : Nat) : Prop :=
  (w=2 ∧ e=2 ∧ s=2) ∨ (w=2 ∧ e=3 ∧ s=1) ∨ (w=3 ∧ e=2 ∧ s=1) ∨
  (w=2 ∧ e=4 ∧ s=0) ∨ (w=3 ∧ e=3 ∧ s=0) ∨ (w=4 ∧ e=2 ∧ s=0)

theorem half_floors {F : Family} (valid : IsPacking 33 F) (env : Envelope) :
    2≤westCost F ∧ 2≤eastCost F := by
  unfold westCost eastCost
  rw [observed_cost,observed_cost]
  exact ⟨two_per_half valid env false,two_per_half valid env true⟩

theorem five_strata {F : Family} (valid : IsPacking 33 F) (env : Envelope) (five : (topHoles F).card=5) :
    Five (westCost F) (eastCost F) (seamCost F) := by
  obtain ⟨w,e⟩ := half_floors valid env
  have total := history_ledger valid
  unfold Five
  omega

theorem six_strata {F : Family} (valid : IsPacking 33 F) (env : Envelope) (six : (topHoles F).card=6) :
    Six (westCost F) (eastCost F) (seamCost F) := by
  obtain ⟨w,e⟩ := half_floors valid env
  have total := history_ledger valid
  unfold Six
  omega

/-- Both histories use the same original family and absolute overhang. The
opposing half is reflected only in column coordinates. -/
structure Joined {F : Family} (valid : IsPacking 33 F) : Prop where
  sweeps : ∀ rev, HalfHistory (pending emptyGroup emptyGroup)
    (observations F rev (width rev) 0) (finish valid rev)
  clear16 : Disjoint (finish valid false).now (finish valid true).next
  clear17 : Disjoint (finish valid false).next (finish valid true).now
  holes16 : Finset.range 16 \ ((finish valid false).now∪(finish valid true).next) = localHoles F false 16
  holes17 : Finset.range 16 \ ((finish valid false).next∪(finish valid true).now) = localHoles F false 17
  spill16 : ((finish valid false).now∪(finish valid true).next) \ Finset.range 16 = actualMask F 16 16
  spill17 : ((finish valid false).next∪(finish valid true).now) \ Finset.range 16 = actualMask F 16 17

theorem joined {F : Family} (valid : IsPacking 33 F) : Joined valid :=
  ⟨recorded_half valid,(physical_clear valid).1,(physical_clear valid).2,
   (seam_rows valid).1,(seam_rows valid).2,(seam_spill valid).1,(seam_spill valid).2⟩

theorem five_history {F : Family} (valid : IsPacking 33 F) (env : Envelope) (five : (topHoles F).card=5) :
    Joined valid ∧ Five (westCost F) (eastCost F) (seamCost F) :=
  ⟨joined valid,five_strata valid env five⟩

theorem six_history {F : Family} (valid : IsPacking 33 F) (env : Envelope) (six : (topHoles F).card=6) :
    Joined valid ∧ Six (westCost F) (eastCost F) (seamCost F) :=
  ⟨joined valid,six_strata valid env six⟩

end CapDP.UpperChart



/-! Physical consistency of the nine-row cap followed by two and five extra rows. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection

def bandCover (F : Family) (lo hi : Nat) : Tile := upperCovered F hi \ upperCovered F lo

theorem upper_mono (F : Family) {lo hi : Nat} (le : lo≤hi) : upperCovered F lo ⊆ upperCovered F hi := by
  intro p used
  obtain ⟨i,j,a,b,irow,jcol,ha,hb,chosen,cell⟩ := (upper_witness ..).mp used
  exact (upper_witness ..).mpr ⟨i,j,a,b,by omega,jcol,ha,hb,chosen,cell⟩

theorem band_witness {F : Family} (valid : IsPacking 33 F) (lo hi : Nat) (p : Cell) :
    p∈bandCover F lo hi ↔ ∃ i j a b : Nat, lo≤i ∧ i<hi ∧ j<31 ∧ a≤1 ∧ b≤1 ∧
      vCells i j a b∈F ∧ p∈vCells i j a b := by
  constructor
  · intro member
    obtain ⟨high,old⟩ := Finset.mem_sdiff.mp member
    obtain ⟨i,j,a,b,up,col,ha,hb,chosen,pt⟩ := (upper_witness ..).mp high
    have lower : lo≤i := by
      by_contra! tooEarly
      exact old ((upper_witness ..).mpr ⟨i,j,a,b,tooEarly,col,ha,hb,chosen,pt⟩)
    exact ⟨i,j,a,b,lower,up,col,ha,hb,chosen,pt⟩
  · rintro ⟨i,j,a,b,lower,up,col,ha,hb,chosen,pt⟩
    refine Finset.mem_sdiff.mpr ⟨(upper_witness ..).mpr ⟨i,j,a,b,up,col,ha,hb,chosen,pt⟩,?_⟩
    exact fun prior => Finset.disjoint_left.mp (lower_tile_disjoint valid ha hb lower chosen) pt prior

theorem inherited_disjoint (F : Family) (lo hi : Nat) :
    Disjoint (upperCovered F lo) (bandCover F lo hi) := by
  apply Finset.disjoint_left.mpr
  intro p old recent
  exact (Finset.mem_sdiff.mp recent).2 old

/-- A measured extension cell is occupied exactly by its inherited
overhang or by a tile anchored in the newly admitted rows. -/
theorem staged_cell {F : Family} (valid : IsPacking 33 F) {lo hi r c : Nat}
    (lower : lo≤r) (upper : r<hi) :
    (r,c)∈covered F ↔ r∈actualMask F lo c ∨ (r,c)∈bandCover F lo hi := by
  have whole := (core_ages valid hi c r upper).trans (upper_ages valid hi c r).symm
  have old : (r,c)∈upperCovered F lo → (r,c)∈upperCovered F hi :=
    fun hit => upper_mono F (by omega) hit
  rw [whole,mem_actualMask,bandCover,Finset.mem_sdiff]
  tauto

/-- At cuts separated by at least two rows the new open overhang comes
entirely from this extension. The inherited and newly placed tile sets
are still disjoint throughout the larger board. -/
theorem staged_spill (F : Family) {lo hi r c : Nat} (gap : lo+2≤hi) :
    r∈actualMask F hi c ↔ hi≤r ∧ (r,c)∈bandCover F lo hi := by
  rw [mem_actualMask,bandCover,Finset.mem_sdiff]
  constructor
  · rintro ⟨recent,over⟩
    refine ⟨over,recent,?_⟩
    intro old
    have bound := overhang_bound old
    omega
  · rintro ⟨over,recent,_⟩
    exact ⟨recent,over⟩

def prefixHoles (F : Family) (h : Nat) : Tile := (holes 33 F).filter (fun p => p.1<h)
def bandHoles (F : Family) (lo hi : Nat) : Tile := (holes 33 F).filter (fun p => lo≤p.1 ∧ p.1<hi)

theorem prefix_card (F : Family) {lo hi : Nat} (le : lo≤hi) :
    (prefixHoles F lo).card+(bandHoles F lo hi).card=(prefixHoles F hi).card := by
  have disj : Disjoint (prefixHoles F lo) (bandHoles F lo hi) := by
    apply Finset.disjoint_left.mpr
    intro p old new
    have a := (Finset.mem_filter.mp old).2
    have b := (Finset.mem_filter.mp new).2.1
    omega
  have eq : prefixHoles F lo ∪ bandHoles F lo hi = prefixHoles F hi := by
    ext p
    simp only [prefixHoles,bandHoles,Finset.mem_union,Finset.mem_filter]
    grind
  rw [←Finset.card_union_of_disjoint disj,eq]

theorem staged_cost (F : Family) :
    (prefixHoles F 9).card+(bandHoles F 9 11).card+(bandHoles F 11 16).card=(prefixHoles F 16).card := by
  rw [prefix_card F (show 9≤11 by decide),prefix_card F (show 11≤16 by decide)]

def LayerRun (F : Family) (h : Nat) : Prop :=
  (pending emptyGroup emptyGroup,maskColumns F h 33 0) ∈
    evaluate (Finset.range h) (columns F h 33 0) (pending emptyGroup emptyGroup)

structure Staged (F : Family) : Prop where
  nine : LayerRun F 9
  eleven : LayerRun F 11
  sixteen : LayerRun F 16
  union9 : ∀ r c, 9≤r → r<11 →
    ((r,c)∈covered F ↔ r∈actualMask F 9 c ∨ (r,c)∈bandCover F 9 11)
  union11 : ∀ r c, 11≤r → r<16 →
    ((r,c)∈covered F ↔ r∈actualMask F 11 c ∨ (r,c)∈bandCover F 11 16)
  spill11 : ∀ r c, r∈actualMask F 11 c ↔ 11≤r ∧ (r,c)∈bandCover F 9 11
  spill16 : ∀ r c, r∈actualMask F 16 c ↔ 16≤r ∧ (r,c)∈bandCover F 11 16

theorem staged_history {F : Family} (valid : IsPacking 33 F) : Staged F :=
  ⟨registered_interface_in_transfer valid 9,registered_interface_in_transfer valid 11,
   registered_interface_in_transfer valid 16,fun _ _ low high => staged_cell valid low high,
   fun _ _ low high => staged_cell valid low high,fun _ _ => staged_spill F (by decide),
   fun _ _ => staged_spill F (by decide)⟩

end CapDP.UpperChart



/-! Physical geometry of a full-width extension below a specified inherited interface. -/
namespace CapDP.BandChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerPhysical (chart chart_packing absCol absAnchor absArm world)
open CapDP.UpperChart (bandCover band_witness upper_witness)
open CapDP.PhysicalImage CapDP.SymbolicImage

abbrev normalized (F : Family) (lo : Nat) := chart F lo 31 false

theorem band_chart {F : Family} (valid : IsPacking 33 F) (lo h r c : Nat) (inside : lo+h≤31) :
    (r,c)∈upperCovered (normalized F lo) h ↔ (lo+r,c)∈bandCover F lo (lo+h) := by
  constructor
  · intro hit
    obtain ⟨i,j,a,b,hi,hj,ha,hb,chosen,cell⟩ := (upper_witness ..).mp hit
    have original := CapDP.LowerPhysical.chart_tile_image chosen
    have eq := CapDP.LowerPhysical.shape_image lo false i j a b (by omega) ha hb
    have worldPt : world lo false (r,c)∈(vCells i j a b).image (world lo false) :=
      Finset.mem_image.mpr ⟨_,cell,rfl⟩
    rw [eq] at original worldPt
    exact (band_witness valid ..).mpr ⟨lo+i,j,a,b,by omega,by omega,hj,ha,hb,original,worldPt⟩
  · intro hit
    obtain ⟨i,j,a,b,low,up,hj,ha,hb,chosen,cell⟩ := (band_witness valid ..).mp hit
    have undo : lo+(i-lo)=i := by omega
    have chosen' : vCells (i-lo) j a b∈normalized F lo := by
      apply CapDP.LowerPhysical.chart_tile (by omega) hj hj ha hb
      simpa only [undo,absAnchor,absArm,Bool.false_eq_true,↓reduceIte] using chosen
    apply (upper_witness ..).mpr
    refine ⟨i-lo,j,a,b,by omega,hj,ha,hb,chosen',?_⟩
    have bounds := (mem_shape ha hb).mp cell
    apply (mem_shape ha hb).mpr
    omega

abbrev chartValid {F : Family} (valid : IsPacking 33 F) (lo : Nat) := chart_packing valid lo 31 false

noncomputable abbrev grp {F : Family} (valid : IsPacking 33 F) (lo h c : Nat) :=
  actualGroup (chartValid valid lo) h c

noncomputable abbrev lag {F : Family} (valid : IsPacking 33 F) (lo h c n : Nat) :=
  aged (chartValid valid lo) h c n

noncomputable def state {F : Family} (valid : IsPacking 33 F) (lo h c : Nat) : Boundary :=
  pending (lag valid lo h c 2) (lag valid lo h c 1)

def inherited (F : Family) (lo c : Nat) : Rows :=
  (Finset.range 2).filter (fun r => lo+r∈actualMask F lo c)

theorem mem_inherited (F : Family) (lo r c : Nat) : r∈inherited F lo c ↔ lo+r∈actualMask F lo c := by
  constructor
  · intro x
    exact (Finset.mem_filter.mp x).2
  · intro x
    have bound := overhang_bound ((mem_actualMask ..).mp x).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),x⟩

def full (s : Boundary) (g : CapDP.GeometryTransfer.Group) (p : Rows) := s.now∪g.first∪p

theorem active_band {F : Family} (valid : IsPacking 33 F) (lo h r c : Nat) (inside : lo+h≤31) :
    r∈(state valid lo h c).now∪(grp valid lo h c).first ↔ (lo+r,c)∈bandCover F lo (lo+h) := by
  have hband := upper_ages (chartValid valid lo) h c r
  have now : lag valid lo h c 0=grp valid lo h c := by simp [lag,grp,aged]
  change _ ↔ r∈(lag valid lo h c 2).last ∨ r∈(lag valid lo h c 1).middle ∨
    r∈(lag valid lo h c 0).first at hband
  rw [now] at hband
  rw [←band_chart valid lo h r c inside,hband]
  simp only [state,pending,Finset.mem_union]
  tauto

theorem exact_full {F : Family} (valid : IsPacking 33 F) (lo h r c : Nat) (inside : lo+h≤31) :
    r∈full (state valid lo h c) (grp valid lo h c) (inherited F lo c) ↔
      (lo+r,c)∈upperCovered F (lo+h) := by
  rw [full,Finset.mem_union,active_band valid lo h r c inside,mem_inherited,mem_actualMask,
    bandCover,Finset.mem_sdiff]
  have monotone : (lo+r,c)∈upperCovered F lo → (lo+r,c)∈upperCovered F (lo+h) :=
    fun hit => CapDP.UpperChart.upper_mono F (by omega) hit
  have bound : lo≤lo+r := by omega
  tauto

theorem clears {F : Family} (valid : IsPacking 33 F) (lo h c : Nat) (inside : lo+h≤31) :
    Disjoint (state valid lo h c).now (grp valid lo h c).first ∧
    Disjoint (state valid lo h c).next (grp valid lo h c).middle ∧
    Disjoint ((state valid lo h c).now∪(grp valid lo h c).first) (inherited F lo c) := by
  have fit := (fits_pending ..).mpr (actual_fit (chartValid valid lo) h c)
  refine ⟨fit.1,fit.2.1,Finset.disjoint_left.mpr ?_⟩
  intro r tile pre
  have fresh := (active_band valid lo h r c inside).mp tile
  have old := ((mem_actualMask ..).mp ((mem_inherited ..).mp pre)).1
  exact (Finset.mem_sdiff.mp fresh).2 old

theorem state_step {F : Family} (valid : IsPacking 33 F) (lo h c : Nat) :
    advance (state valid lo h c) (grp valid lo h c)=state valid lo h (c+1) := by
  have two : lag valid lo h (c+1) 2=lag valid lo h c 1 := by
    by_cases pos : 1≤c
    · simp only [lag,aged,if_pos pos,if_pos (show 2≤c+1 by omega),show c+1-2=c-1 by omega]
    · simp only [lag,aged,if_neg pos,if_neg (show ¬2≤c+1 by omega)]
  have one : lag valid lo h (c+1) 1=grp valid lo h c := by simp [lag,grp,aged]
  rw [state,state,one,two,advance_pending]

def layerRows (F : Family) (lo h c : Nat) : Rows :=
  (Finset.range h).filter (fun r => (lo+r,c)∈holes 33 F)

theorem exact_holes {F : Family} (valid : IsPacking 33 F) (lo h c : Nat)
    (inside : lo+h≤31) (hc : c<33) :
    Finset.range h \ full (state valid lo h c) (grp valid lo h c) (inherited F lo c) =
      layerRows F lo h c := by
  ext r
  by_cases row : r<h
  · have on : (lo+r,c)∈board 33 := mem_board.mpr ⟨by omega,hc⟩
    have within : lo+r<lo+h := by omega
    have allCover := (upper_ages valid (lo+h) c (lo+r)).trans (core_ages valid (lo+h) c (lo+r) within).symm
    simp only [Finset.mem_sdiff,Finset.mem_range,layerRows,Finset.mem_filter,row,true_and,holes,on,
      exact_full valid lo h r c inside,allCover]
  · simp [layerRows,row]

def inputDigit (F : Family) (lo c : Nat) : PairDigit :=
  pairBits (decide (lo∈actualMask F lo c)) (decide (lo+1∈actualMask F lo c))

def outputDigit (h : Nat) (filled : Rows) : PairDigit :=
  pairBits (decide (h∈filled)) (decide (h+1∈filled))

theorem exact_spill {F : Family} (valid : IsPacking 33 F) (lo h c : Nat) (inside : lo+h≤31) :
    outputDigit h (full (state valid lo h c) (grp valid lo h c) (inherited F lo c)) =
      inputDigit F (lo+h) c := by
  unfold outputDigit inputDigit
  have bit (r : Nat) (over : h≤r) :
      (r∈full (state valid lo h c) (grp valid lo h c) (inherited F lo c)) ↔
      lo+r∈actualMask F (lo+h) c := by
    rw [exact_full valid lo h r c inside,mem_actualMask,and_iff_left (show lo+h≤lo+r by omega)]
  have a := propext (bit h (by omega))
  have b := propext (bit (h+1) (by omega))
  rw [a,b,show lo+(h+1)=lo+h+1 by omega]

end CapDP.BandChart



/-! A packed, provenance-preserving sweep of an added two- or five-row band. -/
namespace CapDP.BandRun
open OMA.S_oeis_a214294 Packing33Pilot CapDP.GeometryTransfer CapDP.BitTransfer
open CapDP.PhysicalProjection CapDP.InterfaceProjection CapDP.PhysicalImage CapDP.SymbolicImage
open CapDP.BandChart

def inputRows (p : PairDigit) : Rows :=
  (Finset.range 2).filter (fun r => p.val.testBit r=true)

theorem encode_input (p : PairDigit) : encode (inputRows p)=p.val := by
  have check : ∀ d : PairDigit, encode (inputRows d)=d.val := by decide
  exact check p

theorem physical_input (F : Family) (lo c : Nat) :
    inputRows (inputDigit F lo c)=inherited F lo c := by
  ext r
  by_cases hr : r<2
  · interval_cases r <;>
      simp only [inputRows,Finset.mem_filter,Finset.mem_range,inputDigit,pair_low,pair_high,
        decide_eq_true_eq,mem_inherited,Nat.add_zero] <;> omega
  · simp [inputRows,inherited,hr]

def clear (s : Carry) (g : Bits) (p : PairDigit) : Prop :=
  (s.x &&& g.x)=0 ∧ (s.y &&& g.y)=0 ∧ ((s.x ||| g.x) &&& p.val)=0

instance (s : Carry) (g : Bits) (p : PairDigit) : Decidable (clear s g p) := by
  unfold clear
  infer_instance

def filled (s : Carry) (g : Bits) (p : PairDigit) : Nat := s.x ||| g.x ||| p.val

def unfilledRows (h full : Nat) : Rows :=
  (Finset.range h).filter (fun r => full.testBit r=false)

def emittedDigit (h full : Nat) : PairDigit :=
  pairBits (full.testBit h) (full.testBit (h+1))

theorem full_bits (s : Boundary) (g : CapDP.GeometryTransfer.Group) (p : PairDigit) :
    filled (packState s) (pack g) p=encode (full s g (inputRows p)) := by
  simp only [filled,full,packState,pack,encode_or,encode_input]

theorem actual_clear {F : Family} (valid : IsPacking 33 F) (lo h c : Nat) (bound : lo+h≤31) :
    clear (packState (state valid lo h c)) (pack (grp valid lo h c)) (inputDigit F lo c) := by
  obtain ⟨a,b,d⟩ := clears valid lo h c bound
  have loOK := (disjoint_iff_zero ..).mp a
  have hiOK := (disjoint_iff_zero ..).mp b
  have preOK := (disjoint_iff_zero ..).mp d
  rw [encode_or,←physical_input,encode_input] at preOK
  exact ⟨loOK,hiOK,preOK⟩

theorem vacant_bits (h : Nat) (set : Rows) : unfilledRows h (encode set)=Finset.range h \ set := by
  ext r
  have b := bit_encode set r
  simp only [unfilledRows,Finset.mem_filter,Finset.mem_sdiff]
  cases hbit : (encode set).testBit r <;> simp_all

theorem spill_bits (h : Nat) (set : Rows) : emittedDigit h (encode set)=outputDigit h set := by
  have atRow (r : Nat) : (encode set).testBit r=decide (r∈set) := by
    apply CapDP.PhysicalImage.bool_ext
    rw [bit_encode,decide_eq_true_eq]
  rw [emittedDigit,outputDigit,atRow,atRow]

structure Letter where
  input : PairDigit
  output : PairDigit
  holes : Rows

def observation (F : Family) (lo h c : Nat) : Letter :=
  ⟨inputDigit F lo c,inputDigit F (lo+h) c,layerRows F lo h c⟩

def raster (F : Family) (lo h : Nat) : Nat → Nat → List Letter
  | 0, _ => []
  | n+1, c => observation F lo h c :: raster F lo h n (c+1)

/-- A single selected column group with incoming inherited 2-bit digit.
The stored carry contains only tiles anchored in this added band. -/
structure Arc (h c : Nat) (s t : Carry) (l : Letter) : Prop where
  group_exists : ∃ g ∈ enumerate (columnTiles 33 h c), clear s g l.input ∧
    takeStep s g=t ∧ emittedDigit h (filled s g l.input)=l.output ∧
    unfilledRows h (filled s g l.input)=l.holes

theorem physical_arc {F : Family} (valid : IsPacking 33 F) (lo h c : Nat)
    (bound : lo+h≤31) (hc : c<33) :
    Arc h c (packState (state valid lo h c)) (packState (state valid lo h (c+1))) (observation F lo h c) := by
  constructor
  have pool := selected_mem (chosen_selection (chartValid valid lo) h c)
  have chosen := (enumerate_spec (columnTiles 33 h c) (pack (grp valid lo h c))).mpr
    ⟨grp valid lo h c,pool,rfl⟩
  refine ⟨_,chosen,actual_clear valid lo h c bound,?_,?_,?_⟩
  · rw [takeStep_refines,state_step]
  · change emittedDigit h (filled _ _ (inputDigit F lo c))=inputDigit F (lo+h) c
    rw [full_bits,physical_input,spill_bits,exact_spill valid lo h c bound]
  · change unfilledRows h (filled _ _ (inputDigit F lo c))=layerRows F lo h c
    rw [full_bits,physical_input,vacant_bits,exact_holes valid lo h c bound hc]

inductive Sweep (h : Nat) : Nat → Carry → List Letter → Carry → Prop
  | done (c : Nat) (s : Carry) : Sweep h c s [] s
  | step {c : Nat} {s t z : Carry} {l : Letter} {ls : List Letter}
      (edge : Arc h c s t l) (rest : Sweep h (c+1) t ls z) : Sweep h c s (l::ls) z

theorem physical_sweep {F : Family} (valid : IsPacking 33 F) (lo h n c : Nat)
    (bound : lo+h≤31) (within : c+n≤33) :
    Sweep h c (packState (state valid lo h c)) (raster F lo h n c) (packState (state valid lo h (c+n))) := by
  induction n generalizing c with
  | zero => exact Sweep.done _ _
  | succ n ih =>
    have rest := ih (c+1) (by omega)
    rw [show c+1+n=c+(n+1) by omega] at rest
    exact Sweep.step (physical_arc valid lo h c bound (by omega)) rest

theorem registered_band_sweep {F : Family} (valid : IsPacking 33 F) (lo h : Nat) (bound : lo+h≤31) :
    Sweep h 0 ⟨0,0⟩ (raster F lo h 33 0) ⟨0,0⟩ := by
  have run := physical_sweep valid lo h 33 0 bound (by decide)
  have start : state valid lo h 0=pending emptyGroup emptyGroup := by simp [state,lag,aged]
  have stop : state valid lo h 33=pending emptyGroup emptyGroup := by
    have a : aged (chartValid valid lo) h 33 2=emptyGroup := by
      simpa only [aged,if_pos (by decide : 2≤33)] using beyond_edge (chartValid valid lo) h 31 (by decide)
    have b : aged (chartValid valid lo) h 33 1=emptyGroup := by
      simpa only [aged,if_pos (by decide : 1≤33)] using beyond_edge (chartValid valid lo) h 32 (by decide)
    exact congrArg₂ pending a b
  have blank : packState (pending emptyGroup emptyGroup)=⟨0,0⟩ := by decide
  simpa only [Nat.zero_add,start,stop,blank] using run

theorem nine_two_five {F : Family} (valid : IsPacking 33 F) :
    Sweep 2 0 ⟨0,0⟩ (raster F 9 2 33 0) ⟨0,0⟩ ∧
      Sweep 5 0 ⟨0,0⟩ (raster F 11 5 33 0) ⟨0,0⟩ :=
  ⟨registered_band_sweep valid 9 2 (by decide),registered_band_sweep valid 11 5 (by decide)⟩

end CapDP.BandRun



/-! Soundness of the exact-charge product of input and output cap-interface languages. -/
namespace CapDP.BandProduct
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.BitTransfer CapDP.PhysicalImage CapDP.SymbolicImage
open CapDP.BandChart CapDP.BandRun

def cost : List Letter → Nat
  | [] => 0
  | x::xs => x.holes.card+cost xs

def check (ic oc : Children) (h : Nat) : Nat → Nat → Nat → Nat → Carry → Nat → Bool
  | 0, _, src, dst, s, rem => decide (src≠1 ∨ s≠⟨0,0⟩ ∨ rem≠0 ∨ dst=1)
  | n+1, c, src, dst, s, rem =>
    if src=0 then true else
      (List.finRange 4).all fun p =>
        let a := ic src p
        if a=0 then true else
          (enumerate (columnTiles 33 h c)).all fun g =>
            if clear s g p then
              let f := filled s g p
              let fee := (unfilledRows h f).card
              if fee≤rem then check ic oc h n (c+1) a (oc dst (emittedDigit h f)) (takeStep s g) (rem-fee)
              else true
            else true

theorem inclusion (ic oc : Children) (dead : ∀ i, ic 0 i=0) {h c : Nat}
    {s z : Carry} {letters : List Letter} (run : Sweep h c s letters z) (stop : z=⟨0,0⟩)
    {src dst rem : Nat} (checked : check ic oc h letters.length c src dst s rem=true)
    (budget : rem=cost letters) (input : Reads ic src (letters.map Letter.input)) :
    Reads oc dst (letters.map Letter.output) := by
  induction run generalizing src dst rem with
  | done c s =>
    change decide (src≠1 ∨ s≠⟨0,0⟩ ∨ rem≠0 ∨ dst=1)=true at checked
    rcases of_decide_eq_true checked with h|h|h|h
    · exact (h input).elim
    · exact (h stop).elim
    · exact (h budget).elim
    · exact h
  | @step c s t z l ls edge rest ih =>
    by_cases empty : src=0
    · subst src
      exact (dead_rejects ic dead _ input).elim
    by_cases childEmpty : ic src l.input=0
    · change Reads ic (ic src l.input) (ls.map Letter.input) at input
      rw [childEmpty] at input
      exact (dead_rejects ic dead _ input).elim
    obtain ⟨g,member,allow,next,out,holes⟩ := edge.group_exists
    change rem=l.holes.card+cost ls at budget
    have enough : (unfilledRows h (filled s g l.input)).card≤rem := by rw [holes]; omega
    simp only [List.length_cons,check,if_neg empty] at checked
    have pOK := List.all_eq_true.mp checked l.input (List.mem_finRange _)
    simp only [if_neg childEmpty] at pOK
    have gOK := List.all_eq_true.mp pOK g member
    simp only [if_pos allow,if_pos enough,next,out,holes] at gOK
    exact ih stop gOK (by omega) input

def maskWord (F : Family) (k n c : Nat) : List PairDigit := sample (inputDigit F k) n c

theorem input_word (F : Family) (lo h n c : Nat) :
    (raster F lo h n c).map Letter.input=maskWord F lo n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons _) (ih (c+1))

theorem output_word (F : Family) (lo h n c : Nat) :
    (raster F lo h n c).map Letter.output=maskWord F (lo+h) n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons _) (ih (c+1))

theorem raster_cost (F : Family) (lo h n c : Nat) :
    cost (raster F lo h n c)=∑ i ∈ Finset.range n, (layerRows F lo h (c+i)).card := by
  induction n generalizing c with
  | zero => simp [raster,cost]
  | succ n ih =>
    change (layerRows F lo h c).card+cost (raster F lo h n (c+1))=_
    rw [ih (c+1),Finset.sum_range_succ']
    have shift : (fun j => (layerRows F lo h (c+(j+1))).card) =
        (fun j => (layerRows F lo h (c+1+j)).card) := by
      funext i
      rw [show c+(i+1)=c+1+i by omega]
    rw [shift,Nat.add_zero,Nat.add_comm]

def points (F : Family) (lo h c : Nat) : Tile := (layerRows F lo h c).image (fun r => (lo+r,c))

theorem mem_points (F : Family) (lo h r c j : Nat) :
    (r,j)∈points F lo h c ↔ (r,j)∈CapDP.UpperChart.bandHoles F lo (lo+h) ∧ c=j := by
  constructor
  · intro hit
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hit
    have er : lo+u=r := congrArg Prod.fst eq
    have ec : c=j := congrArg Prod.snd eq
    obtain ⟨br,hole⟩ := Finset.mem_filter.mp hu
    have row := Finset.mem_range.mp br
    refine ⟨Finset.mem_filter.mpr ⟨?_,?_⟩,ec⟩
    · simpa only [er,ec] using hole
    · change lo≤r ∧ r<lo+h
      omega
  · rintro ⟨hit,rfl⟩
    obtain ⟨hole,hr⟩ := Finset.mem_filter.mp hit
    change lo≤r ∧ r<lo+h at hr
    have undo : lo+(r-lo)=r := by omega
    refine Finset.mem_image.mpr ⟨r-lo,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,?_⟩
    · change (lo+(r-lo),c)∈holes 33 F
      rwa [undo]
    · change (lo+(r-lo),c)=(r,c)
      rw [undo]

theorem band_cost (F : Family) (lo h : Nat) :
    cost (raster F lo h 33 0)=(CapDP.UpperChart.bandHoles F lo (lo+h)).card := by
  have byCol : (Finset.range 33).biUnion (points F lo h)=CapDP.UpperChart.bandHoles F lo (lo+h) := by
    ext p
    obtain ⟨r,c⟩ := p
    constructor
    · intro hit
      obtain ⟨j,_,part⟩ := Finset.mem_biUnion.mp hit
      exact ((mem_points ..).mp part).1
    · intro hit
      have cb := (mem_board.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hit).1).1).2
      exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_range.mpr cb,(mem_points ..).mpr ⟨hit,rfl⟩⟩
  have dj : ((Finset.range 33 : Finset Nat) : Set Nat).PairwiseDisjoint (points F lo h) := by
    intro c _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨r,k⟩ a b
    exact ne (((mem_points ..).mp a).2.trans ((mem_points ..).mp b).2.symm)
  rw [raster_cost,←byCol,Finset.card_biUnion dj]
  apply Finset.sum_congr rfl
  intro c _
  symm
  change ((layerRows F lo h c).image (fun r => (lo+r,c))).card=(layerRows F lo h (0+c)).card
  rw [Nat.zero_add]
  apply Finset.card_image_of_injective
  intro a b eq
  have hrow : lo+a=lo+b := congrArg Prod.fst eq
  omega

theorem physical_inclusion {F : Family} (valid : IsPacking 33 F) (lo h : Nat) (inside : lo+h≤31)
    (ic oc : Children) (dead : ∀ i, ic 0 i=0) (src dst rem : Nat)
    (pass : check ic oc h 33 0 src dst ⟨0,0⟩ rem=true)
    (ledger : rem=(CapDP.UpperChart.bandHoles F lo (lo+h)).card)
    (input : Reads ic src (maskWord F lo 33 0)) : Reads oc dst (maskWord F (lo+h) 33 0) := by
  have run := registered_band_sweep valid lo h inside
  have n : (raster F lo h 33 0).length=33 := by
    have aux (m c : Nat) : (raster F lo h m c).length=m := by
      induction m generalizing c with
      | zero => rfl
      | succ m ih => simp only [raster,List.length_cons,ih]
    exact aux 33 0
  have cert : check ic oc h (raster F lo h 33 0).length 0 src dst ⟨0,0⟩ rem=true := by rwa [n]
  rw [←input_word F lo h 33 0] at input
  rw [←output_word F lo h 33 0]
  exact inclusion ic oc dead run rfl cert (ledger.trans (band_cost F lo h).symm) input

end CapDP.BandProduct
