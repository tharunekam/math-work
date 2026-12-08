import BoxMeanReflectionsCore

namespace E138Regularity.Higher
open Finset
open scoped BigOperators ComplexConjugate

def lowerVertexCount {m : ℕ} (b : Fin m → Bool) : ℕ := ∑ i, if b i then 0 else 1

private theorem count_cons {m : ℕ} (b : Bool) (v : Fin m → Bool) :
    lowerVertexCount (Fin.cons b v)=(if b then 0 else 1)+lowerVertexCount v := by
  simp only [lowerVertexCount,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

private theorem bool_vertex_split {M : Type*} [CommMonoid M] {m : ℕ}
    (f : (Fin (m+1) → Bool) → M) :
    (∏ b, f b)=(∏ v : Fin m → Bool, f (Fin.cons true v))*(∏ v : Fin m → Bool, f (Fin.cons false v)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).prod_comp f]
  rw [Fintype.prod_prod_type,Fintype.prod_bool]
  rfl

/-- A label's conjugation count is the number of its lower faces.
This formula permits arbitrary coordinate permutations of a mixed box. -/
theorem signed_product_as_univ (m : ℕ) (F : (Fin m → Bool) → ℂ) :
    signedVertexProduct m F=∏ v, ((fun z:ℂ => conj z)^[lowerVertexCount v]) (F v) := by
  induction m with
  | zero =>
    simp [signedVertexProduct,lowerVertexCount]
  | succ m ih =>
    rw [signedVertexProduct,ih,ih,bool_vertex_split]
    simp only [count_cons,if_true,Bool.false_eq_true,if_false,zero_add,one_add,
      Function.iterate_succ_apply',map_prod]
    exact mul_comm _ _

def endpointReindex {X : Type*} {m : ℕ} (e : Equiv.Perm (Fin m)) :
    (Fin m → X) ≃ (Fin m → X) where
  toFun v := v ∘ e
  invFun v := v ∘ e.symm
  left_inv := by intro v; funext i; simp
  right_inv := by intro v; funext i; simp

private theorem count_reindex {m : ℕ} (e : Equiv.Perm (Fin m)) (v : Fin m → Bool) :
    lowerVertexCount (v ∘ e)=lowerVertexCount v :=
  e.sum_comp (fun i => if v i then 0 else 1)

theorem signed_product_reindex (m : ℕ) (e : Equiv.Perm (Fin m)) (F : (Fin m → Bool) → ℂ) :
    signedVertexProduct m (fun v => F (v ∘ e))=signedVertexProduct m F := by
  simp only [signed_product_as_univ]
  have sum := (endpointReindex (X:=Bool) e).prod_comp
    (fun v => ((fun z:ℂ => conj z)^[lowerVertexCount v]) (F v))
  simpa only [endpointReindex,Equiv.coe_fn_mk,count_reindex] using sum

def permuteBoxFamily {X : Type*} {m : ℕ} (e : Equiv.Perm (Fin m))
    (F : (Fin m → Bool) → (Fin m → X) → ℂ) : (Fin m → Bool) → (Fin m → X) → ℂ :=
  fun label x => F (label ∘ e) (x ∘ e)

theorem product_permuted_family {X : Type*} {m : ℕ} (e : Equiv.Perm (Fin m))
    (F : (Fin m → Bool) → (Fin m → X) → ℂ) (l r : Fin m → X) :
    boxVertexProduct (permuteBoxFamily e F) l r=boxVertexProduct F (l ∘ e) (r ∘ e) :=
  signed_product_reindex m e (fun v => F v (endpointTuple v (l ∘ e) (r ∘ e)))

theorem average_permuted_family {X : Type*} [Fintype X] {m : ℕ} (e : Equiv.Perm (Fin m))
    (F : (Fin m → Bool) → (Fin m → X) → ℂ) :
    endpointBoxAverage (permuteBoxFamily e F)=endpointBoxAverage F := by
  let E := Equiv.prodCongr (endpointReindex (X:=X) e) (endpointReindex (X:=X) e)
  unfold endpointBoxAverage
  simp_rw [product_permuted_family]
  exact Fintype.expect_equiv E _ _ (fun _ => rfl)

end E138Regularity.Higher
