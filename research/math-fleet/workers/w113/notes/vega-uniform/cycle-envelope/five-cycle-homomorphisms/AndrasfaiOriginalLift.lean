import AndrasfaiOriginalMaps
import CycleHomLift
import H1Bridge

open scoped BigOperators
namespace VegaAndrasfaiPhysical
open W113Vega13 VegaBalancedCollapse VegaFibreLift
open VegaAndrasfaiMaps (record label cycleEdge)
open VegaC00Primitive (bit rowMask)

noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 0

def classMap (k : Fin 27) (v : Vertex) : Fin 8 := label k (FlatVega.flatten v)

def Within (k : Fin 27) (w : Vertex → ℝ) : Prop :=
  ∀ v, w v≠0 → bit (record k).1 (FlatVega.flatten v).val=true

private theorem registered_row : ∀ i j : Fin 13,
    bit (rowMask i.val) j.val=true ↔ FlatVega.graph i j := by decide +kernel

theorem forward (k : Fin 27) (w : Vertex → ℝ) (within : Within k w) :
    ∀ v u, w v≠0 → w u≠0 → Adj v u → VegaAndrasfaiEight.graph (classMap k v) (classMap k u) := by
  intro v u hv hu edge
  exact VegaAndrasfaiMaps.edge_forward k _ _ (within v hv) (within u hu)
    ((registered_row _ _).mpr ((FlatVega.graph_agrees v u).mp edge))

/-- Removing any class of the circulant leaves a homomorphism into the five-cycle. -/
def deleteMap (q i : Fin 8) : Fin 5 :=
  match (i.val+12-q.val)%8 with
  | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 4 | 4 => 0 | 5 => 1 | 6 => 3 | _ => 3

theorem delete_forward : ∀ (q i j : Fin 8), i≠q → j≠q →
    VegaAndrasfaiEight.graph i j → cycleEdge (deleteMap q i) (deleteMap q j) := by
  decide +kernel

def HasCycleMap (w : Vertex → ℝ) : Prop :=
  ∃ f : Vertex → Fin 5, ∀ v u, w v≠0 → w u≠0 → Adj v u → cycleEdge (f v) (f u)

theorem every_class (k : Fin 27) (w : Vertex → ℝ) (within : Within k w) (outside : ¬HasCycleMap w)
    (q : Fin 8) : ∃ v, w v≠0 ∧ classMap k v=q := by
  by_contra absent
  apply outside
  refine ⟨fun v => deleteMap q (classMap k v),?_⟩
  intro v u hv hu edge
  exact delete_forward q _ _ (fun eq => absent ⟨v,hv,eq⟩) (fun eq => absent ⟨u,hu,eq⟩)
    (forward k w within v u hv hu edge)

private theorem class_positive (k : Fin 27) (w : Vertex → ℝ) (positive : ∀ v,0≤w v) (q : Fin 8) :
    0≤fiber (classMap k) w q := by
  unfold fiber
  apply Finset.sum_nonneg
  intro v _
  split_ifs <;> first | exact positive v | exact le_rfl

/-- Lift a four-block F3 half to the weighted original Vega graph. -/
theorem mapped_sparse_half (k : Fin 27) (w : Vertex → ℝ) (positive : ∀ v,0≤w v)
    (norm : (∑ v,w v)=1) (within : Within k w) (δ : ℝ)
    (classFloor : ∀ q,δ≤fiber (classMap k) w q) :
    ∃ s : Vertex → ℝ, (∀ v,0≤s v ∧ s v≤w v) ∧ (∑ v,s v)=1/2 ∧
      VegaTransport.form Adj s s/2≤(2-δ)^2/200 := by
  have total := (fiber_mass (classMap k) w).trans norm
  obtain ⟨y,fit,bound⟩ := VegaAndrasfaiEight.sparse_half (fiber (classMap k) w)
    (class_positive k w positive) total δ classFloor
  obtain ⟨box,mass,cost⟩ := VegaHomLift.lift_le (classMap k) Adj VegaAndrasfaiEight.graph w positive
    (forward k w within) y fit.1 (1/2) fit.2
  refine ⟨conditionalLift (classMap k) w y,box,mass,cost.trans ?_⟩
  change (∑ i : Fin 8,∑ j : Fin 8,if VegaAndrasfaiEight.graph i j then y i*y j else 0)/2≤_
  rw [VegaAndrasfaiEight.energy_registered]
  exact bound

/-- In particular the smaller class mass is at least the least positive original
weight on every F3-mappable support admitting no C5 map. -/
theorem extra_support_gap (k : Fin 27) (w : Vertex → ℝ) (positive : ∀ v,0≤w v)
    (norm : (∑ v,w v)=1) (within : Within k w) (outside : ¬HasCycleMap w)
    (α : ℝ) (pointFloor : ∀ v,w v≠0 → α≤w v) :
    ∃ s : Vertex → ℝ, (∀ v,0≤s v ∧ s v≤w v) ∧ (∑ v,s v)=1/2 ∧
      VegaTransport.form Adj s s/2 ≤ 1/50-α*(4-α)/200 := by
  have classFloor (q : Fin 8) : α≤fiber (classMap k) w q := by
    obtain ⟨v,active,image⟩ := every_class k w within outside q
    apply (pointFloor v active).trans
    unfold fiber
    have le := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun u : Vertex => if classMap k u=q then w u else (0:ℝ))
      (fun u _ => by split_ifs <;> first | exact positive u | exact le_rfl)
      (Finset.mem_univ v)
    simpa only [image,if_pos rfl] using le
  obtain ⟨s,box,mass,ub⟩ := mapped_sparse_half k w positive norm within α classFloor
  exact ⟨s,box,mass,by nlinarith only [ub]⟩

end
end VegaAndrasfaiPhysical
#print axioms VegaAndrasfaiPhysical.forward
#print axioms VegaAndrasfaiPhysical.delete_forward
#print axioms VegaAndrasfaiPhysical.every_class
#print axioms VegaAndrasfaiPhysical.mapped_sparse_half
#print axioms VegaAndrasfaiPhysical.extra_support_gap
