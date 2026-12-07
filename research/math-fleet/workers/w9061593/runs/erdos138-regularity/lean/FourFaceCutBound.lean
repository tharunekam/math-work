import BoxDistinguishedVertex

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators ComplexConjugate
open Classical

private theorem signed_product_bound (m : ℕ) (F : (Fin m → Bool) → ℂ)
    (bound : ∀ v, ‖F v‖≤1) : ‖signedVertexProduct m F‖≤1 := by
  induction m with
  | zero => exact bound _
  | succ m ih =>
    simp only [signedVertexProduct,norm_mul,Complex.norm_conj]
    have low := ih (fun z => F (Fin.cons false z)) (fun z => bound _)
    have high := ih (fun z => F (Fin.cons true z)) (fun z => bound _)
    exact (mul_le_mul_of_nonneg_right low (norm_nonneg _)).trans (by simpa using high)

theorem bounded_endpoint_average {X : Type*} [Fintype X] [Nonempty X] {m : ℕ}
    (F : (Fin m → Bool) → (Fin m → X) → ℂ) (bound : ∀ v z, ‖F v z‖≤1) :
    ‖endpointBoxAverage F‖≤1 := by
  have pt (e : (Fin m → X)×(Fin m → X)) : ‖boxVertexProduct F e.1 e.2‖≤1 :=
    signed_product_bound m _ (fun v => bound v _)
  exact (complex_norm_expect_le _).trans (by
    simpa only [Fintype.expect_const] using Finset.expect_le_expect (s:=univ) (fun e _ => pt e))

private def quadMask (a b c d : Bool) : Fin 4 → Bool :=
  Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0)))

private noncomputable def cutVertex {X : Type*} (f : (Fin 4 → X) → ℂ)
    (g : Fin 4 → (Fin 4 → X) → ℂ) (v : Fin 4 → Bool) (z : Fin 4 → X) : ℂ :=
  match v 0,v 1,v 2,v 3 with
  | false,false,false,false => f z
  | true,false,false,false => conj (g 0 z)
  | false,true,false,false => conj (g 1 z)
  | false,false,true,false => conj (g 2 z)
  | false,false,false,true => conj (g 3 z)
  | _,_,_,_ => 1

private theorem mask_repr (v : Fin 4 → Bool) :
    ∃ a b c d : Bool, v=quadMask a b c d :=
  ⟨v 0,v 1,v 2,v 3,by funext i; fin_cases i <;> rfl⟩

private theorem evaluate_cut_box {X : Type*} [Fintype X] [Nonempty X]
    (f : (Fin 4 → X) → ℂ) (g : Fin 4 → (Fin 4 → X) → ℂ)
    (miss : ∀ i z a,g i (Function.update z i a)=g i z) :
    endpointBoxAverage (cutVertex f g)=𝔼 z:Fin 4 → X,f z*∏ i,g i z := by
  classical
  have point (l r : Fin 4 → X) : boxVertexProduct (cutVertex f g) l r=f l*∏ i,g i l := by
    have zero : endpointTuple (quadMask false false false false) l r=l := by funext i; fin_cases i <;> rfl
    have ep0 : endpointTuple (quadMask true false false false) l r=Function.update l 0 (r 0) := by funext j; fin_cases j <;> rfl
    have ep1 : endpointTuple (quadMask false true false false) l r=Function.update l 1 (r 1) := by funext j; fin_cases j <;> rfl
    have ep2 : endpointTuple (quadMask false false true false) l r=Function.update l 2 (r 2) := by funext j; fin_cases j <;> rfl
    have ep3 : endpointTuple (quadMask false false false true) l r=Function.update l 3 (r 3) := by funext j; fin_cases j <;> rfl
    have unchanged (v : Fin 4 → Bool) : cutVertex f g v (endpointTuple v l r)=cutVertex f g v l := by
      obtain ⟨a,b,c,d,rfl⟩ := mask_repr v
      cases a <;> cases b <;> cases c <;> cases d <;> first
        | rfl
        | exact congrArg f zero
        | exact congrArg (fun z:ℂ => conj z) ((congrArg (g 0) ep0).trans (miss 0 l (r 0)))
        | exact congrArg (fun z:ℂ => conj z) ((congrArg (g 1) ep1).trans (miss 1 l (r 1)))
        | exact congrArg (fun z:ℂ => conj z) ((congrArg (g 2) ep2).trans (miss 2 l (r 2)))
        | exact congrArg (fun z:ℂ => conj z) ((congrArg (g 3) ep3).trans (miss 3 l (r 3)))
    unfold boxVertexProduct
    simp only [unchanged]
    simp [signedVertexProduct,cutVertex,Fin.prod_univ_succ,map_mul,Complex.conj_conj,
      mul_assoc,mul_comm,mul_left_comm]
  unfold endpointBoxAverage
  simp_rw [point]
  calc
    _ = 𝔼 z:Fin 4 → X, 𝔼 _r:Fin 4 → X, f z*∏ i,g i z := by
      simpa only [univ_product_univ] using Finset.expect_product univ univ
        (fun e : (Fin 4 → X)×(Fin 4 → X) => f e.1*∏ i,g i e.1)
    _ = _ := by simp only [Fintype.expect_const]

/-- A function correlated with four bounded factors, each independent
of its designated coordinate, has a large ordinary four-dimensional
box average. This is the comparison that permits removal of arbitrary
endpoint restrictions when descending to the smaller physical group. -/
theorem four_face_cut_bound {X : Type*} [Fintype X] [Nonempty X]
    (f : (Fin 4 → X) → ℂ) (g : Fin 4 → (Fin 4 → X) → ℂ)
    (miss : ∀ i z a,g i (Function.update z i a)=g i z)
    (bounds : ∀ i z, ‖g i z‖≤1) {δ : ℝ} (pos : 0<δ)
    (corr : δ≤‖𝔼 z:Fin 4 → X,f z*∏ i,g i z‖) :
    δ^16 ≤ 32768*‖endpointBoxAverage (fun _ : Fin 4 → Bool => f)‖ := by
  classical
  let v₀ := quadMask false false false false
  have mixed := (evaluate_cut_box f g miss).symm
  rw [mixed] at corr
  apply distinguished_quartic_vertex (cutVertex f g) v₀ pos corr
  intro v unequal
  apply bounded_endpoint_average
  intro _ z
  obtain ⟨a,b,c,d,rfl⟩ := mask_repr v
  cases a <;> cases b <;> cases c <;> cases d <;> first
    | exact False.elim (unequal rfl)
    | exact (by simpa [cutVertex,quadMask,Complex.norm_conj] using bounds 0 z)
    | exact (by simpa [cutVertex,quadMask,Complex.norm_conj] using bounds 1 z)
    | exact (by simpa [cutVertex,quadMask,Complex.norm_conj] using bounds 2 z)
    | exact (by simpa [cutVertex,quadMask,Complex.norm_conj] using bounds 3 z)
    | simp [cutVertex,quadMask]

end E138Regularity.Higher
