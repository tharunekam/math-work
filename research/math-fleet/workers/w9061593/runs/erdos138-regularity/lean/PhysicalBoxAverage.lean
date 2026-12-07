import BoxCoordinatePermutation

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators ComplexConjugate
open Classical

def physicalCubeVertex {G : Type*} [AddCommGroup G] {m : ℕ}
    (x : G) (h : Fin m → G) (v : Fin m → Bool) : G :=
  x+∑ i, if v i then h i else 0

noncomputable def physicalCubeProduct {G : Type*} [AddCommGroup G] {m : ℕ}
    (F : (Fin m → Bool) → G → ℂ) (x : G) (h : Fin m → G) : ℂ :=
  signedVertexProduct m (fun v => F v (physicalCubeVertex x h v))

private theorem sum_lifted_endpoints {G : Type*} [AddCommGroup G] {m : ℕ}
    (l h : Fin m → G) (v : Fin m → Bool) :
    (∑ i,endpointTuple v l (l+h) i)=physicalCubeVertex (∑ i,l i) h v := by
  unfold physicalCubeVertex
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases bit : v i <;> simp [endpointTuple,bit]

theorem lifted_box_product {G : Type*} [AddCommGroup G] {m : ℕ}
    (F : (Fin m → Bool) → G → ℂ) (l h : Fin m → G) :
    boxVertexProduct (fun v z => F v (∑ i,z i)) l (l+h)=physicalCubeProduct F (∑ i,l i) h := by
  simp only [boxVertexProduct,physicalCubeProduct,sum_lifted_endpoints]

private theorem physical_expect_cons {G : Type*} [Fintype G] {n : ℕ} (F : (Fin (n+1) → G) → ℂ) :
    (𝔼 v,F v)=𝔼 a:G, 𝔼 t:Fin n → G,F (Fin.cons a t) := by
  classical
  calc
    _ = 𝔼 z:G×(Fin n → G), F (Fin.cons z.1 z.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n+1) => G) _ _ (fun _ => rfl)).symm
    _ = _ := by simpa only [univ_product_univ] using
      Finset.expect_product (univ : Finset G) (univ : Finset (Fin n → G))
        (fun z : G×(Fin n → G) => F (Fin.cons z.1 z.2))

theorem mean_sum_of_coordinates {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (F : G → ℂ) :
    (𝔼 l : Fin (n+1) → G,F (∑ i,l i))=𝔼 x:G,F x := by
  rw [physical_expect_cons,Finset.expect_comm]
  have shift (t:Fin n → G) :
      (𝔼 a:G, F (∑ i,Fin.cons a t i))=𝔼 x:G,F x := by
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact Fintype.expect_equiv (Equiv.addRight (∑ i,t i)) _ _ (fun _ => rfl)
  simp only [shift,Fintype.expect_const]

/-- A diagonal endpoint box on a finite abelian group is its ordinary
cyclic Gowers cube, with uniform independent basepoint and directions.
This identity allows a bounded interval function to be embedded into
a new prime and measured by its genuine normalized Gowers energy. -/
theorem endpoint_average_as_physical_cube {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (F : (Fin (n+1) → Bool) → G → ℂ) :
    endpointBoxAverage (fun v z => F v (∑ i,z i))=
      𝔼 x:G, 𝔼 h:Fin (n+1) → G, physicalCubeProduct F x h := by
  classical
  let W := fun v z => F v (∑ i,z i)
  have pick (l : Fin (n+1) → G) :
      (𝔼 r : Fin (n+1) → G, boxVertexProduct W l r)=
        𝔼 h : Fin (n+1) → G,physicalCubeProduct F (∑ i,l i) h := by
    calc
      _ = 𝔼 h : Fin (n+1) → G, boxVertexProduct W l (l+h) :=
        (Fintype.expect_equiv (Equiv.addLeft l) _ _ (fun _ => rfl)).symm
      _ = _ := by simp only [W,lifted_box_product]
  unfold endpointBoxAverage
  change (𝔼 e : (Fin (n+1) → G)×(Fin (n+1) → G), boxVertexProduct W e.1 e.2)=_
  rw [show (𝔼 e : (Fin (n+1) → G)×(Fin (n+1) → G), boxVertexProduct W e.1 e.2)=
    𝔼 l:Fin (n+1) → G, 𝔼 r:Fin (n+1) → G,boxVertexProduct W l r from
      by simpa only [univ_product_univ] using Finset.expect_product univ univ
        (fun e : (Fin (n+1) → G)×(Fin (n+1) → G) => boxVertexProduct W e.1 e.2)]
  simp only [pick]
  exact mean_sum_of_coordinates n (fun x => 𝔼 h : Fin (n+1) → G,physicalCubeProduct F x h)

end E138Regularity.Higher
