import RegisteredDerivativeFamilies

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators ComplexConjugate

/-- The alternating product of values at all Boolean vertices. The
lower face is conjugated and the upper face retains its orientation. -/
noncomputable def signedVertexProduct : (m : ℕ) → ((Fin m → Bool) → ℂ) → ℂ
  | 0, F => F Fin.elim0
  | m+1, F => conj (signedVertexProduct m (fun t => F (Fin.cons false t)))*
    signedVertexProduct m (fun t => F (Fin.cons true t))

theorem signed_vertex_mul (m : ℕ) (F H : (Fin m → Bool) → ℂ) :
    signedVertexProduct m (fun b => F b*H b)=signedVertexProduct m F*signedVertexProduct m H := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [signedVertexProduct,ih,map_mul]; ring

theorem signed_vertex_conj (m : ℕ) (F : (Fin m → Bool) → ℂ) :
    signedVertexProduct m (fun b => conj (F b))=conj (signedVertexProduct m F) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [signedVertexProduct,ih,map_mul,Complex.conj_conj]

def endpointTuple {X : Type*} {m : ℕ} (v : Fin m → Bool) (l r : Fin m → X) :
    Fin m → X := fun i => if v i then r i else l i

private theorem endpoint_cons {X : Type*} {m : ℕ} (bit : Bool) (v : Fin m → Bool)
    (a b : X) (l r : Fin m → X) :
    endpointTuple (Fin.cons bit v) (Fin.cons a l) (Fin.cons b r) =
      Fin.cons (if bit then b else a) (endpointTuple v l r) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

noncomputable def boxVertexProduct {X : Type*} {m : ℕ}
    (F : (Fin m → Bool) → (Fin m → X) → ℂ) (l r : Fin m → X) : ℂ :=
  signedVertexProduct m (fun v => F v (endpointTuple v l r))

def fixedHeadFunctions {X : Type*} {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) (bit : Bool) (a : X) :
    (Fin m → Bool) → (Fin m → X) → ℂ := fun v t => F (Fin.cons bit v) (Fin.cons a t)

theorem product_head_faces {X : Type*} {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) (a b : X) (l r : Fin m → X) :
    boxVertexProduct F (Fin.cons a l) (Fin.cons b r) =
      conj (boxVertexProduct (fixedHeadFunctions F false a) l r)*
        boxVertexProduct (fixedHeadFunctions F true b) l r := by
  simp only [boxVertexProduct,signedVertexProduct,fixedHeadFunctions,endpoint_cons,
    if_true,if_false,Bool.false_eq_true]

theorem product_combined_faces {X : Type*} {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) (a b : X) (l r : Fin m → X) :
    boxVertexProduct F (Fin.cons a l) (Fin.cons b r) = boxVertexProduct
      (fun v t => conj (fixedHeadFunctions F false a v t)*fixedHeadFunctions F true b v t) l r := by
  rw [product_head_faces]
  simp only [boxVertexProduct,signed_vertex_mul,signed_vertex_conj]

/-- Single-coordinate Cauchy–Schwarz in a form suitable for arithmetic
mean bounds on all diagonal box averages. This also works when some
fibers vanish, without dividing by any fiber energy. -/
theorem conditional_box_reflection {I : Type*} [Fintype I] (L R : I → ℂ) :
    ‖𝔼 i : I, conj (L i)*R i‖ ≤
      ((𝔼 i : I, Complex.normSq (L i))+(𝔼 i : I, Complex.normSq (R i)))/2 := by
  have pt (i : I) : ‖conj (L i)*R i‖ ≤
      (Complex.normSq (L i)+Complex.normSq (R i))/2 := by
    rw [norm_mul,Complex.norm_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    nlinarith only [sq_nonneg (‖L i‖-‖R i‖)]
  refine (complex_norm_expect_le _).trans ((Finset.expect_le_expect (s:=univ) (fun i _ => pt i)).trans ?_)
  rw [show (fun i:I => (Complex.normSq (L i)+Complex.normSq (R i))/2) =
    (fun i => (Complex.normSq (L i)+Complex.normSq (R i))*(1/2)) by funext i; ring]
  rw [← Finset.expect_mul,Finset.expect_add_distrib]
  exact le_of_eq (by ring)

end E138Regularity.Higher
