import BitTransfer
import BitFrontier
import LowerTransfer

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
