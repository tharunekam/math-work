import BoxDistinguishedVertex
import PhysicalBoxAverage
import FourFaceCutBound

namespace E138Regularity.Higher
open Finset
open scoped BigOperators ComplexConjugate
open Classical

private def oppositeCorner (b : Bool) : Fin 4 → Bool := fun i => if i=0 then b else !b

private theorem opposite_true_ne_false : oppositeCorner true ≠ oppositeCorner false := by
  intro eq
  have h := congrFun eq 0
  simp [oppositeCorner] at h

private theorem neither_origin (b : Bool) : oppositeCorner b ≠ fun _ : Fin 4 => false := by
  intro eq
  cases b
  · have h := congrFun eq 1
    simp [oppositeCorner] at h
  · have h := congrFun eq 0
    simp [oppositeCorner] at h

def allEndpointsInside {X : Type*} (S : Finset X) (l r : Fin 4 → X) : Prop :=
  (∀ i,l i∈S) ∧ ∀ i,r i∈S

private theorem antipodal_cover {X : Type*} (S : Finset X) (l r : Fin 4 → X) :
    (∀ i,endpointTuple (oppositeCorner true) l r i∈S) ∧
      (∀ i,endpointTuple (oppositeCorner false) l r i∈S) ↔ allEndpointsInside S l r := by
  constructor
  · rintro ⟨A,B⟩
    constructor <;> intro i
    · by_cases h : i=0
      · simpa [endpointTuple,oppositeCorner,h] using B i
      · simpa [endpointTuple,oppositeCorner,h] using A i
    · by_cases h : i=0
      · simpa [endpointTuple,oppositeCorner,h] using A i
      · simpa [endpointTuple,oppositeCorner,h] using B i
  · rintro ⟨A,B⟩
    constructor <;> intro i <;> by_cases h : i=0 <;> simp [endpointTuple,oppositeCorner,h,A,B]

private theorem iter_conj_zero (n : ℕ) : ((fun z:ℂ => conj z)^[n]) 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply',ih]

private theorem zero_box_factor {X : Type*} {m : ℕ}
    (F : (Fin m → Bool) → (Fin m → X) → ℂ) (l r : Fin m → X)
    (v : Fin m → Bool) (zero : F v (endpointTuple v l r)=0) : boxVertexProduct F l r=0 := by
  classical
  unfold boxVertexProduct
  rw [signed_product_as_univ]
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  rw [zero,iter_conj_zero]

private noncomputable def windowVertex {X : Type*} (S : Finset X) (f : (Fin 4 → X) → ℂ)
    (v : Fin 4 → Bool) (z : Fin 4 → X) : ℂ := by
  classical exact if v=oppositeCorner true ∨ v=oppositeCorner false then
    (if ∀ i,z i∈S then f z else 0) else f z

theorem restrict_box_at_two_vertices {X : Type*} (S : Finset X)
    (f : (Fin 4 → X) → ℂ) (l r : Fin 4 → X) :
    boxVertexProduct (windowVertex S f) l r = if allEndpointsInside S l r then
      boxVertexProduct (fun _ : Fin 4 → Bool => f) l r else 0 := by
  classical
  by_cases valid : allEndpointsInside S l r
  · rw [if_pos valid]
    have good := (antipodal_cover S l r).mpr valid
    unfold boxVertexProduct
    apply congrArg (signedVertexProduct 4)
    funext v
    by_cases a : v=oppositeCorner true
    · subst v
      simp [windowVertex,good.1]
    · by_cases b : v=oppositeCorner false
      · subst v
        simp [windowVertex,good.2]
      · simp [windowVertex,a,b]
  · rw [if_neg valid]
    by_cases first : ∀ i,endpointTuple (oppositeCorner true) l r i∈S
    · have last : ¬∀ i,endpointTuple (oppositeCorner false) l r i∈S :=
        fun h => valid ((antipodal_cover S l r).mp ⟨first,h⟩)
      exact zero_box_factor _ _ _ (oppositeCorner false) (by simp [windowVertex,last])
    · exact zero_box_factor _ _ _ (oppositeCorner true) (by simp [windowVertex,first])

/-- Positive energy on an endpoint window forces ordinary unweighted
U4 energy in the new cyclic host. The distinguished all-lower vertex
retains the original signal. Two other, opposite, vertices absorb
all eight endpoint cutoffs, with no changes to its Fourier phase. -/
theorem localized_diagonal_forces_cyclic_u4 {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (f : G → ℂ) (bounded : ∀ x, ‖f x‖≤1) {δ : ℝ} (pos : 0<δ)
    (signal : δ≤‖𝔼 e : (Fin 4 → G)×(Fin 4 → G), if allEndpointsInside S e.1 e.2 then
      boxVertexProduct (fun (_ : Fin 4 → Bool) z => f (∑ i,z i)) e.1 e.2 else 0‖) :
    δ^16 ≤ 32768*‖𝔼 x:G, 𝔼 h:Fin 4 → G, physicalCubeProduct (fun _ : Fin 4 → Bool => f) x h‖ := by
  classical
  let g := fun z : Fin 4 → G => f (∑ i,z i)
  let H := windowVertex S g
  let v₀ := fun _ : Fin 4 => false
  have hmix : δ≤‖endpointBoxAverage H‖ := by
    simpa only [endpointBoxAverage,H,g,restrict_box_at_two_vertices] using signal
  have bound (v : Fin 4 → Bool) (z : Fin 4 → G) : ‖H v z‖≤1 := by
    dsimp only [H,windowVertex,g]
    split
    · split
      · exact bounded _
      · simp
    · exact bounded _
  have others (v : Fin 4 → Bool) (_ : v≠v₀) :
      ‖endpointBoxAverage (fun _ : Fin 4 → Bool => H v)‖≤1 :=
    bounded_endpoint_average (fun _ : Fin 4 → Bool => H v) (fun _ z => bound v z)
  have gain := distinguished_quartic_vertex H v₀ pos hmix others
  have first : H v₀=g := by
    funext z
    simp [H,windowVertex,v₀,Ne.symm (neither_origin true),Ne.symm (neither_origin false)]
  rw [first] at gain
  simpa only [g,endpoint_average_as_physical_cube] using gain

end E138Regularity.Higher
