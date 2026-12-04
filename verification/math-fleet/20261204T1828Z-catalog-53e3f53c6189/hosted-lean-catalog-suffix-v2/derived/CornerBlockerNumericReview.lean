import CornerIncidenceReview
import CornerBlockerReview
import CounterCap3Review

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-! One numeric assignment for the standalone corner argument.
    The model is constructed from an official packing with three northwest
    holes missing from the 658-pattern catalog. Equalities to the original
    saved clause rows remain separate finite-data obligations. -/

open OMA.S_oeis_a214294 Std.Sat
open Packing35.PatternNormalizationReview
namespace Packing35.CornerBlockerNumericReview

def rank (p : Cell) : ℕ := 17*p.1+p.2

def holeId (p : Cell) : ℕ := 1153+rank p

theorem region_bounds (p : Cell) :
    p ∈ CornerBlockerReview.region ↔ p.1 < 17 ∧ p.2 < 17 := by
  rcases p with ⟨r,c⟩
  simp [CornerBlockerReview.region,PhysicalSymmetryReview.corner,board] <;> omega

theorem nw_region : CornerIncidenceReview.nw = CornerBlockerReview.region := by
  ext p
  rw [region_bounds]
  simp only [CornerIncidenceReview.nw,Finset.mem_product,Finset.mem_range]

theorem rank_lt {p : Cell} (hp : p ∈ CornerBlockerReview.region) : rank p < 289 := by
  have bounds := (region_bounds p).mp hp
  dsimp [rank]
  omega

theorem rank_inj {p q : Cell} (hp : p ∈ CornerBlockerReview.region)
    (hq : q ∈ CornerBlockerReview.region) (same : rank p = rank q) : p = q := by
  rcases p with ⟨r,c⟩
  rcases q with ⟨r',c'⟩
  have bp := (region_bounds (r,c)).mp hp
  have bq := (region_bounds (r',c')).mp hq
  simp only [rank] at same
  apply Prod.ext <;> dsimp <;> omega

theorem rank_point (p : CornerIncidenceReview.Position) :
    rank (CornerIncidenceReview.point p) = p.val := by
  simp only [rank,CornerIncidenceReview.point]
  omega

theorem point_rank (p : Cell) (hp : p ∈ CornerBlockerReview.region) :
    CornerIncidenceReview.point ⟨rank p,rank_lt hp⟩ = p := by
  rcases p with ⟨r,c⟩
  have bounds := (region_bounds (r,c)).mp hp
  apply Prod.ext <;> simp only [CornerIncidenceReview.point,rank] <;> omega

def encodedHoles (F : Family) : Finset ℕ :=
  (CornerBlockerReview.nwHoles F).image rank

theorem encoded_card (F : Family) :
    (encodedHoles F).card = (CornerBlockerReview.nwHoles F).card := by
  unfold encodedHoles
  apply Finset.card_image_of_injOn
  intro p hp q hq same
  exact rank_inj (CornerBlockerReview.nw_inside F hp)
    (CornerBlockerReview.nw_inside F hq) same

theorem mem_encoded (F : Family) (p : Cell) (inside : p ∈ CornerBlockerReview.region) :
    rank p ∈ encodedHoles F ↔ p ∈ CornerBlockerReview.nwHoles F := by
  constructor
  · intro member
    obtain ⟨q,hq,same⟩ := Finset.mem_image.mp member
    have eq := rank_inj (CornerBlockerReview.nw_inside F hq) inside same
    simpa only [eq] using hq
  · intro member
    exact Finset.mem_image.mpr ⟨p,member,rfl⟩

theorem physical_holes (F : Family) (p : CornerIncidenceReview.Position) :
    CornerIncidenceReview.physical F (1153+p.val) =
      decide (p.val ∈ encodedHoles F) := by
  have inside : CornerIncidenceReview.point p ∈ CornerBlockerReview.region := by
    rw [← nw_region]
    exact CornerIncidenceReview.point_mem p
  have mem : p.val ∈ encodedHoles F ↔
      CornerIncidenceReview.point p ∈ CornerBlockerReview.nwHoles F := by
    simpa only [rank_point] using mem_encoded F (CornerIncidenceReview.point p) inside
  rw [CornerIncidenceReview.physical_hole_nw,nw_region]
  change decide (CornerIncidenceReview.point p ∈ CornerBlockerReview.nwHoles F) =
    decide (p.val ∈ encodedHoles F)
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_iff] using mem.symm

theorem physical_on_region (F : Family) (p : Cell)
    (inside : p ∈ CornerBlockerReview.region) :
    CornerIncidenceReview.physical F (holeId p) =
      CornerBlockerReview.holeValue (CornerBlockerReview.nwHoles F) p := by
  unfold holeId
  rw [CornerIncidenceReview.physical_hole_nw F ⟨rank p,rank_lt inside⟩,
    point_rank p inside,nw_region]
  rfl

def extendedPhysical (F : Family) : ℕ → Bool :=
  CornerCounterReview.extend (CornerIncidenceReview.physical F) (encodedHoles F)

theorem extended_outside (F : Family) (v : ℕ)
    (outside : v < 1442 ∨ 2308 < v) :
    extendedPhysical F v = CornerIncidenceReview.physical F v :=
  CornerCounterReview.extend_outside _ _ v outside

theorem extended_on_region (F : Family) (p : Cell)
    (inside : p ∈ CornerBlockerReview.region) :
    extendedPhysical F (holeId p) =
      CornerBlockerReview.holeValue (CornerBlockerReview.nwHoles F) p := by
  have bound : holeId p < 1442 := by
    have h := rank_lt inside
    dsimp [holeId]
    omega
  rw [extended_outside F _ (Or.inl bound)]
  exact physical_on_region F p inside

theorem clause_transport (c : CNF.Clause Cell) (v w : Cell → Bool)
    (sat : c.eval v = true) (same : ∀ lit ∈ c,w lit.1 = v lit.1) :
    c.eval w = true := by
  obtain ⟨lit,mem,yes⟩ := List.any_eq_true.mp sat
  apply List.any_eq_true.mpr
  exact ⟨lit,mem,by simpa only [same lit mem] using yes⟩

theorem negative_inside (S : Tile) (inside : S ⊆ CornerBlockerReview.region)
    (lit : Cell × Bool) (mem : lit ∈ CornerBlockerReview.negativeClause S) :
    lit.1 ∈ CornerBlockerReview.region := by
  classical
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact inside (Finset.mem_toList.mp hp)

theorem exact_inside (S : Tile) (inside : S ⊆ CornerBlockerReview.region)
    (lit : Cell × Bool)
    (mem : lit ∈ CornerBlockerReview.exactClause CornerBlockerReview.region S) :
    lit.1 ∈ CornerBlockerReview.region := by
  classical
  rcases List.mem_append.mp mem with negative | positive
  · exact negative_inside S inside lit negative
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp positive
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hp)).1

theorem two_patterns_inside :
    ∀ S ∈ CornerBlockerReview.twoHolePatterns,S ⊆ CornerBlockerReview.region := by
  decide +kernel

theorem counter_extended (F : Family)
    (three : (CornerBlockerReview.nwHoles F).card = 3) :
    ((CornerCounterReview.formula CornerCounterReview.orderedPrimitives).relabel
      CornerCounterReview.varCode).eval (extendedPhysical F) = true := by
  have cap : (encodedHoles F).card ≤ 3 := le_of_eq ((encoded_card F).trans three)
  exact CornerCounterReview.dimacs_formula_extends _ _ cap (physical_holes F)

theorem incidence_extended {F : Family} (packing : IsPacking 35 F)
    (qs : List CornerIncidenceReview.Primitive)
    (good : ∀ q ∈ qs,q.valid) :
    (CornerIncidenceReview.formula qs).eval (extendedPhysical F) = true := by
  simp only [CornerIncidenceReview.formula,CNF.eval,List.all_toArray,
    List.all_eq_true,List.mem_map]
  rintro c ⟨q,hq,rfl⟩
  exact q.physical_extension packing (good q hq) (extendedPhysical F)
    (fun v hv => extended_outside F v (Or.inl hv))

theorem triple_extended (F : Family)
    (three : (CornerBlockerReview.nwHoles F).card = 3)
    (missing : ∀ i : PatternIndex,CornerBlockerReview.nwHoles F ≠ pattern i) :
    (CornerBlockerReview.tripleBlockers.relabel holeId).eval (extendedPhysical F) = true := by
  rw [CNF.eval_relabel]
  simp only [CornerBlockerReview.tripleBlockers,CNF.eval,List.all_toArray,
    List.all_eq_true,List.mem_map]
  rintro c ⟨i,_,rfl⟩
  apply clause_transport _ _ _
    (CornerBlockerReview.missing_equal_size (pattern i) (CornerBlockerReview.nwHoles F)
      ((pattern_card i).trans three.symm) (Ne.symm (missing i)))
  intro lit mem
  exact extended_on_region F lit.1 (negative_inside (pattern i) (pattern_inside i) lit mem)

theorem double_extended (F : Family)
    (three : (CornerBlockerReview.nwHoles F).card = 3) :
    (CornerBlockerReview.doubleBlockers.relabel holeId).eval (extendedPhysical F) = true := by
  rw [CNF.eval_relabel]
  simp only [CornerBlockerReview.doubleBlockers,CNF.eval,List.all_toArray,
    List.all_eq_true,List.mem_map]
  rintro c ⟨S,hm,rfl⟩
  apply clause_transport _ _ _
    (CornerBlockerReview.exactClause_three_vs_two CornerBlockerReview.region S
      (CornerBlockerReview.nwHoles F) (CornerBlockerReview.nw_inside F)
      (CornerBlockerReview.twoHole_card S hm) three)
  intro lit mem
  exact extended_on_region F lit.1 (exact_inside S (two_patterns_inside S hm) lit mem)

/-- A hypothetical missing pattern supplies one consistent numeric model.
    The incidence list is arbitrary but each primitive must be geometrically
    valid. Connecting it and the blocker lists to all saved rows remains open. -/
theorem physical_missing_model (F : Family) (packing : IsPacking 35 F)
    (three : (CornerBlockerReview.nwHoles F).card = 3)
    (missing : ∀ i : PatternIndex,CornerBlockerReview.nwHoles F ≠ pattern i)
    (qs : List CornerIncidenceReview.Primitive) (good : ∀ q ∈ qs,q.valid) :
    ∃ a : ℕ → Bool,
      (∀ v,v < 1442 → a v = CornerIncidenceReview.physical F v) ∧
      (CornerIncidenceReview.formula qs).eval a = true ∧
      ((CornerCounterReview.formula CornerCounterReview.orderedPrimitives).relabel
        CornerCounterReview.varCode).eval a = true ∧
      (CornerBlockerReview.tripleBlockers.relabel holeId).eval a = true ∧
      (CornerBlockerReview.doubleBlockers.relabel holeId).eval a = true := by
  exact ⟨extendedPhysical F,fun v hv => extended_outside F v (Or.inl hv),
    incidence_extended packing qs good,counter_extended F three,
    triple_extended F three missing,double_extended F three⟩

#print axioms region_bounds
#print axioms nw_region
#print axioms rank_lt
#print axioms rank_inj
#print axioms rank_point
#print axioms point_rank
#print axioms encoded_card
#print axioms mem_encoded
#print axioms physical_holes
#print axioms physical_on_region
#print axioms extended_outside
#print axioms extended_on_region
#print axioms clause_transport
#print axioms negative_inside
#print axioms exact_inside
#print axioms two_patterns_inside
#print axioms counter_extended
#print axioms incidence_extended
#print axioms triple_extended
#print axioms double_extended
#print axioms physical_missing_model
end Packing35.CornerBlockerNumericReview
