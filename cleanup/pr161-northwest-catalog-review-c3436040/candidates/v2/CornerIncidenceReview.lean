import RegionEncoding35Review
import ConcreteCatalog35Review

/-! Whole-footprint model of the standalone northwest corner incidence slice.
    Native standalone IDs: selected tiles 1..1152, holes 1153..1441.
    The ordered DIMACS row identity is established in a separate finite certificate. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294 Std.Sat
namespace Packing35.CornerIncidenceReview

abbrev Position := Fin 289

def nw : Tile := Finset.range 17 ×ˢ Finset.range 17

def point (p : Position) : Cell := (p.val / 17, p.val % 17)

theorem point_mem (p : Position) : point p ∈ nw := by
  simp only [point, nw, Finset.mem_product, Finset.mem_range]
  constructor
  · omega
  · omega

theorem nw_inside : nw ⊆ board 35 := by
  rintro ⟨r,c⟩ h
  simp only [nw, Finset.mem_product, Finset.mem_range] at h
  apply mem_board.mpr
  dsimp
  omega

/-- Same lexicographic order as allSlots; written as products for its Nodup proof. -/
def slots : List Slot :=
  (List.finRange 33).product ((List.finRange 33).product
    ((List.finRange 2).product (List.finRange 2)))

def selected (t : Slot) : Prop :=
  t.1.val < 17 ∧ t.2.1.val < 17 ∧
    (t.1.val + 2*t.2.2.1.val < 17 ∨ t.2.1.val + 2*t.2.2.2.val < 17)

instance (t : Slot) : Decidable (selected t) := inferInstanceAs (Decidable
  (t.1.val < 17 ∧ t.2.1.val < 17 ∧
    (t.1.val + 2*t.2.2.1.val < 17 ∨ t.2.1.val + 2*t.2.2.2.val < 17)))

theorem selected_iff (t : Slot) : selected t ↔ (slotShape t ∩ nw).Nonempty := by
  rcases t with ⟨i,j,a,b⟩
  change (i.val < 17 ∧ j.val < 17 ∧
    (i.val+2*a.val < 17 ∨ j.val+2*b.val < 17)) ↔
    (vCells i.val j.val a.val b.val ∩ nw).Nonempty
  have ha : a.val ≤ 1 := by omega
  have hb : b.val ≤ 1 := by omega
  constructor
  · rintro ⟨hi,hj,hor⟩
    rcases hor with hrow | hcol
    · refine ⟨(i.val+2*a.val,j.val), Finset.mem_inter.mpr ⟨?_,?_⟩⟩
      · exact (mem_shape ha hb).mpr ⟨by omega,by omega,by omega,by omega,Or.inl rfl⟩
      · simpa only [nw,Finset.mem_product,Finset.mem_range] using And.intro hrow hj
    · refine ⟨(i.val,j.val+2*b.val), Finset.mem_inter.mpr ⟨?_,?_⟩⟩
      · exact (mem_shape ha hb).mpr ⟨by omega,by omega,by omega,by omega,Or.inr rfl⟩
      · simpa only [nw,Finset.mem_product,Finset.mem_range] using And.intro hi hcol
  · rintro ⟨⟨r,c⟩,h⟩
    have tile := (mem_shape ha hb).mp (Finset.mem_inter.mp h).1
    have corner := (Finset.mem_inter.mp h).2
    simp only [nw,Finset.mem_product,Finset.mem_range] at corner
    change i.val < 17 ∧ j.val < 17 ∧
      (i.val+2*a.val < 17 ∨ j.val+2*b.val < 17)
    rcases tile.2.2.2.2 with hr | hc <;> omega

def catalog : List Slot := slots.filter (fun t => decide (selected t))

theorem slots_nodup : slots.Nodup := by
  exact (List.nodup_finRange 33).product ((List.nodup_finRange 33).product
    ((List.nodup_finRange 2).product (List.nodup_finRange 2)))

theorem catalog_nodup : catalog.Nodup := slots_nodup.filter _

theorem mem_catalog (t : Slot) : t ∈ catalog ↔ (slotShape t ∩ nw).Nonempty := by
  have listed : t ∈ slots := by
    rcases t with ⟨i,j,a,b⟩
    change (i,(j,(a,b))) ∈ (List.finRange 33) ×ˢ
      ((List.finRange 33) ×ˢ ((List.finRange 2) ×ˢ (List.finRange 2)))
    exact List.mem_product.mpr ⟨List.mem_finRange i, List.mem_product.mpr
      ⟨List.mem_finRange j, List.mem_product.mpr ⟨List.mem_finRange a,List.mem_finRange b⟩⟩⟩
  simpa only [catalog,List.mem_filter,listed,true_and,decide_eq_true_eq]
    using selected_iff t

theorem catalog_length : catalog.length = 1152 := by decide

abbrev Index := Fin catalog.length

def shapeAt (i : Index) : Tile := slotShape (catalog.get i)

theorem shapeAt_injective : Function.Injective shapeAt := by
  intro i j same
  apply (List.nodup_iff_injective_get.mp catalog_nodup)
  exact slot_inj same

theorem catalog_complete {tile : Tile} (legal : tile ∈ placements 35)
    (meeting : (tile ∩ nw).Nonempty) : ∃ i : Index, shapeAt i = tile := by
  obtain ⟨t,rfl⟩ := shape_representable legal
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem_catalog t).mpr meeting)
  exact ⟨i,congrArg slotShape hi⟩

def tileCode (i : Index) : ℕ := i.val+1

def holeCode (p : Position) : ℕ := 1153+p.val

theorem tileCode_injective : Function.Injective tileCode := by
  intro i j same
  apply Fin.ext
  simp only [tileCode] at same
  omega

theorem holeCode_injective : Function.Injective holeCode := by
  intro i j same
  apply Fin.ext
  simp only [holeCode] at same
  omega

theorem tileCode_ne_holeCode (i : Index) (p : Position) : tileCode i ≠ holeCode p := by
  have lim : i.val < 1152 := by simpa only [catalog_length] using i.isLt
  simp only [tileCode,holeCode]
  omega

/-- Complete physical meaning of all original incidence variables. Unused IDs are false. -/
def physical (F : Family) (v : ℕ) : Bool :=
  if h : 1 ≤ v ∧ v ≤ catalog.length then
    decide (shapeAt ⟨v-1,by omega⟩ ∈ F)
  else if h : 1153 ≤ v ∧ v ≤ 1441 then
    decide (point ⟨v-1153,by omega⟩ ∈ holes 35 F)
  else false

theorem physical_tile (F : Family) (i : Index) :
    physical F (tileCode i) = decide (shapeAt i ∈ F) := by
  have h : 1 ≤ i.val+1 ∧ i.val+1 ≤ catalog.length := by omega
  simp only [physical,tileCode,dif_pos h,Nat.add_sub_cancel]

theorem physical_hole (F : Family) (p : Position) :
    physical F (holeCode p) = decide (point p ∈ holes 35 F) := by
  have no : ¬ (1 ≤ 1153+p.val ∧ 1153+p.val ≤ catalog.length) := by
    rw [catalog_length]
    omega
  have yes : 1153 ≤ 1153+p.val ∧ 1153+p.val ≤ 1441 := by omega
  simp only [physical,holeCode,dif_neg no,dif_pos yes,Nat.add_sub_cancel_left]

theorem physical_hole_nw (F : Family) (p : Position) :
    physical F (1153+p.val) = decide (point p ∈ nw ∩ holes 35 F) := by
  change physical F (holeCode p) = _
  rw [physical_hole]
  simp only [Finset.mem_inter,point_mem,true_and]

def tilesAt (cell : Cell) : List Index :=
  (List.finRange catalog.length).filter (fun i => decide (cell ∈ shapeAt i))

inductive Primitive
  | cover (p : Position)
  | conflict (i j : Index)
  | tileHole (i : Index) (p : Position)

def Primitive.valid : Primitive → Prop
  | .cover _ => True
  | .conflict i j => i ≠ j ∧ ¬ Disjoint (shapeAt i) (shapeAt j)
  | .tileHole i p => point p ∈ shapeAt i

instance (q : Primitive) : Decidable q.valid := by
  cases q <;> unfold Primitive.valid <;> infer_instance

def Primitive.clause : Primitive → CNF.Clause ℕ
  | .cover p => ((tilesAt (point p)).map (fun i => (tileCode i,true))) ++ [(holeCode p,true)]
  | .conflict i j => [(tileCode i,false),(tileCode j,false)]
  | .tileHole i p => [(tileCode i,false),(holeCode p,false)]

/-- Every valid incidence clause is satisfied by the actual full physical packing. -/
theorem Primitive.physical {F : Family} (packing : IsPacking 35 F)
    (q : Primitive) (good : q.valid) : q.clause.eval (physical F) = true := by
  cases q with
  | cover p =>
    by_cases hp : point p ∈ holes 35 F
    · apply List.any_eq_true.mpr
      refine ⟨(holeCode p,true),List.mem_append_right _ (by simp),?_⟩
      simp [physical_hole,hp]
    · have covered : point p ∈ covered F := by
        by_contra hc
        exact hp (Finset.mem_sdiff.mpr ⟨nw_inside (point_mem p),hc⟩)
      obtain ⟨tile,ht,hpTile⟩ := Finset.mem_biUnion.mp covered
      change point p ∈ tile at hpTile
      obtain ⟨i,hi⟩ := catalog_complete (packing.1 tile ht)
        ⟨point p,Finset.mem_inter.mpr ⟨hpTile,point_mem p⟩⟩
      have selected : shapeAt i ∈ F := by simpa only [hi] using ht
      have hit : point p ∈ shapeAt i := by simpa only [hi] using hpTile
      apply List.any_eq_true.mpr
      refine ⟨(tileCode i,true),?_,by simp [physical_tile,selected]⟩
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨i,by simp [tilesAt,hit],rfl⟩)
  | conflict i j =>
    obtain ⟨different,clash⟩ := good
    by_cases hs : shapeAt i ∈ F <;> by_cases ht : shapeAt j ∈ F
    · exact False.elim (clash (packing.2 hs ht (fun same => different (shapeAt_injective same))))
    all_goals simp [Primitive.clause,physical_tile,hs,ht]
  | tileHole i p =>
    by_cases hs : shapeAt i ∈ F <;> by_cases hp : point p ∈ holes 35 F
    · have cov : point p ∈ covered F := Finset.mem_biUnion.mpr ⟨shapeAt i,hs,good⟩
      exact False.elim ((Finset.mem_sdiff.mp hp).2 cov)
    all_goals simp [Primitive.clause,physical_tile,physical_hole,hs,hp]

theorem tileCode_lt (i : Index) : tileCode i < 1153 := by
  have h : i.val < 1152 := by simpa only [catalog_length] using i.isLt
  simp only [tileCode]
  omega

theorem holeCode_lt (p : Position) : holeCode p < 1442 := by
  simp only [holeCode]
  omega

theorem Primitive.ids_bounded (q : Primitive) (lit : ℕ × Bool) (mem : lit ∈ q.clause) :
    lit.1 < 1442 := by
  cases q with
  | cover p =>
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact Nat.lt_trans (tileCode_lt i) (by decide)
    · simp only [List.mem_singleton] at h
      subst lit
      exact holeCode_lt p
  | conflict i j =>
    simp only [Primitive.clause,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact Nat.lt_trans (tileCode_lt i) (by decide)
    · exact Nat.lt_trans (tileCode_lt j) (by decide)
  | tileHole i p =>
    simp only [Primitive.clause,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact Nat.lt_trans (tileCode_lt i) (by decide)
    · exact holeCode_lt p

/-- Assigning later auxiliary variables preserves every incidence clause. -/
theorem Primitive.physical_extension {F : Family} (packing : IsPacking 35 F)
    (q : Primitive) (good : q.valid) (b : ℕ → Bool)
    (same : ∀ v, v < 1442 → b v = CornerIncidenceReview.physical F v) : q.clause.eval b = true := by
  obtain ⟨lit,mem,yes⟩ := List.any_eq_true.mp (q.physical packing good)
  apply List.any_eq_true.mpr
  refine ⟨lit,mem,?_⟩
  simpa only [same lit.1 (q.ids_bounded lit mem)] using yes

def formula (qs : List Primitive) : CNF ℕ := ⟨(qs.map Primitive.clause).toArray⟩

theorem formula_physical {F : Family} (packing : IsPacking 35 F)
    (qs : List Primitive) (good : ∀ q ∈ qs,q.valid) :
    (formula qs).eval (physical F) = true := by
  simp only [formula,CNF.eval,List.all_toArray,List.all_eq_true,List.mem_map]
  rintro c ⟨q,hq,rfl⟩
  exact q.physical packing (good q hq)

#print axioms point_mem
#print axioms nw_inside
#print axioms selected_iff
#print axioms catalog_nodup
#print axioms mem_catalog
#print axioms catalog_length
#print axioms shapeAt_injective
#print axioms catalog_complete
#print axioms tileCode_injective
#print axioms holeCode_injective
#print axioms tileCode_ne_holeCode
#print axioms physical_tile
#print axioms physical_hole
#print axioms physical_hole_nw
#print axioms Primitive.physical
#print axioms formula_physical
#print axioms tileCode_lt
#print axioms holeCode_lt
#print axioms Primitive.ids_bounded
#print axioms Primitive.physical_extension
end Packing35.CornerIncidenceReview
