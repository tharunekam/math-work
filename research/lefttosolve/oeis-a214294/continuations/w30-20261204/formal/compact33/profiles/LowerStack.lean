import InterfaceProjection
import BitFrontier

/-! Diagnostic assembly retaining exact statements. -/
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
