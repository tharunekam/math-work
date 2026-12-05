import Mathlib
import W18Defect

namespace W68TriangleFreePentagons

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For a fixed edge u-v, orient the rest of the cycle as u-a-z-b-v.
The four adjacencies and five nonlocal inequalities make all five vertices distinct. -/
structure IsPentagon (u v : V) (t : V × V × V) : Prop where
  ua : G.Adj u t.1
  az : G.Adj t.1 t.2.1
  zb : G.Adj t.2.1 t.2.2
  bv : G.Adj t.2.2 v
  zu : t.2.1 ≠ u
  zv : t.2.1 ≠ v
  av : t.1 ≠ v
  bu : t.2.2 ≠ u
  ab : t.1 ≠ t.2.2

noncomputable def pentagons (u v : V) : Finset (V × V × V) := by
  classical exact Finset.univ.filter (IsPentagon G u v)

private theorem mem_pentagons (u v : V) (t : V × V × V) :
    t ∈ pentagons G u v ↔ IsPentagon G u v t := by classical simp [pentagons]

private theorem impossible_triangle (tri : G.CliqueFree 3) {a b c : V}
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False :=
  tri {a,b,c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)

private theorem covered_iff {u z : V} (ne : u ≠ z) :
    ¬(W18Defect.defectGraph G).Adj u z ↔ ∃ w, G.Adj u w ∧ G.Adj z w := by
  constructor
  · intro h
    have nonempty : G.commonNeighbors u z ≠ ∅ := fun zero => h ⟨ne, zero⟩
    exact Set.nonempty_iff_ne_empty.mpr nonempty
  · rintro ⟨w, uw, zw⟩ bad
    have mem : w ∈ G.commonNeighbors u z := ⟨uw, zw⟩
    rw [bad.2] at mem
    exact mem

/-- In a quadrilateral-free graph the two intermediates are determined by
the opposite vertex, so profiling by opposite vertices counts each cycle once. -/
theorem opposite_injective (free : ¬ (cycleGraph 4).IsContained G) (u v : V) :
    Set.InjOn (fun t : V × V × V => t.2.1) (pentagons G u v) := by
  rintro ⟨a,z,b⟩ h ⟨c,w,d⟩ h' same
  change z = w at same
  subst w
  have left := (mem_pentagons G u v _).mp h
  have right := (mem_pentagons G u v _).mp h'
  have ac : a = c := W18Counting.common_neighbor_unique G free left.zu.symm
    left.ua left.az.symm right.ua right.az.symm
  have bd : b = d := W18Counting.common_neighbor_unique G free left.zv.symm
    left.bv.symm left.zb right.bv.symm right.zb
  cases ac
  cases bd
  rfl

/-- In a triangle-free graph the admissible opposite vertices are exactly
the complement of the union of the endpoint neighborhoods in the leave. -/
theorem opposites_eq (tri : G.CliqueFree 3) {u v : V} (edge : G.Adj u v) :
    (pentagons G u v).image (fun t : V × V × V => t.2.1) =
      ((W18Defect.defectGraph G).neighborFinset u ∪
       (W18Defect.defectGraph G).neighborFinset v)ᶜ := by
  classical
  let D := W18Defect.defectGraph G
  have leave_edge : D.Adj u v := by
    refine ⟨edge.ne, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro a ha
    exact impossible_triangle G tri edge ha.1 ha.2
  ext z
  change z ∈ (pentagons G u v).image _ ↔ z ∈ (D.neighborFinset u ∪ D.neighborFinset v)ᶜ
  simp only [Finset.mem_compl, Finset.mem_union, D.mem_neighborFinset, not_or]
  constructor
  · rintro h
    obtain ⟨⟨a,w,b⟩, mem, equal⟩ := Finset.mem_image.mp h
    change w = z at equal
    subst w
    have hP := (mem_pentagons G u v _).mp mem
    exact ⟨(covered_iff G hP.zu.symm).mpr ⟨a,hP.ua,hP.az.symm⟩,
      (covered_iff G hP.zv.symm).mpr ⟨b,hP.bv.symm,hP.zb⟩⟩
  · rintro ⟨uz,vz⟩
    have zu : z ≠ u := by rintro rfl; exact vz leave_edge.symm
    have zv : z ≠ v := by rintro rfl; exact uz leave_edge
    obtain ⟨a, ua, za⟩ := (covered_iff G zu.symm).mp uz
    obtain ⟨b, vb, zb⟩ := (covered_iff G zv.symm).mp vz
    have av : a ≠ v := by rintro rfl; exact impossible_triangle G tri za zb vb
    have bu : b ≠ u := by rintro rfl; exact impossible_triangle G tri zb za ua
    have ab : a ≠ b := by rintro rfl; exact impossible_triangle G tri edge ua vb
    exact Finset.mem_image.mpr ⟨(a,z,b), (mem_pentagons G u v _).mpr
      ⟨ua,za.symm,zb,vb.symm,zu,zv,av,bu,ab⟩, rfl⟩

/-- The exact triangle-free regular pentagon count at one edge, including the
number of vertices with zero codegree to both endpoints. -/
theorem local_count (tri : G.CliqueFree 3) (free : ¬ (cycleGraph 4).IsContained G)
    {k : ℕ} (regular : G.IsRegularOfDegree k) {u v : V} (edge : G.Adj u v) :
    ((pentagons G u v).card : ℤ) =
      2*((k : ℤ)*(k-1)+1) - Fintype.card V +
      Fintype.card ((W18Defect.defectGraph G).commonNeighbors u v) := by
  classical
  let D := W18Defect.defectGraph G
  let U := D.neighborFinset u
  let W := D.neighborFinset v
  have count : (U∪W)ᶜ.card = (pentagons G u v).card := by
    rw [← opposites_eq G tri edge]
    exact Finset.card_image_of_injOn (opposite_injective G free u v)
  have common : (U∩W).card = Fintype.card (D.commonNeighbors u v) := by
    rw [← Set.toFinset_card]
    congr 1
    ext z
    simp [U, W, SimpleGraph.mem_commonNeighbors]
  have union := Finset.card_union_add_card_inter U W
  have complement := Finset.card_add_card_compl (U ∪ W)
  rw [count] at complement
  rw [common] at union
  have ug : (U.card : ℤ) = (Fintype.card V : ℤ) + k - 1 - k*k :=
    W18Defect.regular_defect_degree_of_c4free G free regular u
  have vg : (W.card : ℤ) = (Fintype.card V : ℤ) + k - 1 - k*k :=
    W18Defect.regular_defect_degree_of_c4free G free regular v
  have both := congrArg Int.ofNat union
  have rest := congrArg Int.ofNat complement
  push_cast at both rest
  nlinarith only [both, rest, ug, vg]

end W68TriangleFreePentagons
