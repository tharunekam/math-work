import AmbientCofactorProjection
import PositivePhysicalCofactorStep

namespace E138Regularity.Higher
open Finset Matrix
open scoped BigOperators

noncomputable def originalIntegerNormal {d : ℕ} (k : Fin d → ℤ) :
    (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ i, (k i:ℝ)*y i
  map_add' x y := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a x := by
    change (∑ i, (k i:ℝ)*(a*x i))=a*(∑ i, (k i:ℝ)*x i)
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by ring)

noncomputable def originalIntegerRowKernel {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℤ) :
    Submodule ℝ (Fin d → ℝ) := ⨅ i, LinearMap.ker (originalIntegerNormal (A i))

theorem mem_original_integer_row_kernel {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℤ)
    (u : Fin d → ℝ) :
    u ∈ originalIntegerRowKernel A ↔ ∀ i, (∑ j, (A i j:ℝ)*u j)=0 := by
  simp only [originalIntegerRowKernel,Submodule.mem_iInf,LinearMap.mem_ker,originalIntegerNormal,
    LinearMap.coe_mk,AddHom.coe_mk]

theorem original_free_rows_fit_dimension {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℤ)
    (free : LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).row) : r≤d := by
  have h := (A.map (Int.castRingHom ℝ)).rank_le_card_width
  simpa only [free.rank_matrix,Fintype.card_fin] using h

/-- A fresh bounded frequency extends the same integer-row state. For
every rational approximation data, the child belongs to the enlarged
kernel. Its original-coordinate lifting equations hold simultaneously. -/
theorem true_cofactor_extends_physical_state {r d W : ℕ}
    (A : Matrix (Fin r) (Fin d) ℤ) (k : Fin d → ℤ)
    (free : LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).row)
    (bound : ∀ i j, |A i j|≤(W:ℤ)) (newBound : ∀ j, |k j|≤(W:ℤ))
    (u : Fin d → ℝ) (inside : u ∈ originalIntegerRowKernel A)
    (separates : ∃ y ∈ originalIntegerRowKernel A, (∑ j,(k j:ℝ)*y j)≠0) :
    let B : Matrix (Fin (r+1)) (Fin d) ℤ := Fin.cons k A
    LinearIndependent ℝ (B.map (Int.castRingHom ℝ)).row ∧
      (∀ i j, |B i j|≤(W:ℤ)) ∧ r+1≤d ∧
      ∃ (v : Fin d → ℤ) (g : ℕ), 0<g ∧
        (g:ℤ)≤((r+1).factorial:ℤ)*(W:ℤ)^(r+1) ∧
        (∀ i, |v i|≤(r.factorial:ℤ)*(W:ℤ)^r) ∧
        ∀ (q s : ℕ) (a : ℤ), ∃ child ∈ originalIntegerRowKernel B, ∀ i,
          ((q*g:ℕ):ℝ)^(s+1)*u i-(((q*g:ℕ):ℝ)^s*(a:ℝ))*(v i:ℝ)-child i=
          (((q*g:ℕ):ℝ)^s*((q:ℝ)*(∑ j,(k j:ℝ)*u j)-(a:ℝ)))*(v i:ℝ) := by
  intro B
  obtain ⟨y,hy,sep⟩ := separates
  have old := (mem_original_integer_row_kernel A y).mp hy
  have lin := prepend_separated_ambient_integer_row A k free y old sep
  obtain ⟨v,g,gp,gcap,vcap,vanish,height⟩ := positive_original_cofactor_from_separation
    A k free bound newBound y old sep
  refine ⟨lin,fun i j => Fin.cases (newBound j) (fun l => bound l j) i,
    original_free_rows_fit_dimension B lin,v,g,gp,gcap,vcap,?_⟩
  have realOld : (fun i => (v i:ℝ)) ∈ originalIntegerRowKernel A := by
    apply (mem_original_integer_row_kernel A _).mpr
    intro i
    exact_mod_cast vanish i
  have realHeight : originalIntegerNormal k (fun i => (v i:ℝ))=(g:ℝ) := by
    change (∑ i, (k i:ℝ)*(v i:ℝ))=(g:ℝ)
    exact_mod_cast height
  intro q s a
  let b := q*g
  let w := fun i => (v i:ℝ)
  let raw := (b:ℝ)^(s+1) • u-((b:ℝ)^s*(a:ℝ)) • w
  let t := (b:ℝ)^s*((q:ℝ)*(originalIntegerNormal k u)-(a:ℝ))
  let child := raw-t • w
  have H := ambient_cofactor_exact_projection (originalIntegerRowKernel A) (originalIntegerNormal k)
    u v q g s a inside realOld realHeight
  have here : child ∈ originalIntegerRowKernel A ⊓ LinearMap.ker (originalIntegerNormal k) := H.1
  have prev := (mem_original_integer_row_kernel A child).mp here.1
  have current : (∑ j,(k j:ℝ)*child j)=0 := LinearMap.mem_ker.mp here.2
  refine ⟨child,(mem_original_integer_row_kernel B child).mpr (fun i => ?_),H.2⟩
  exact Fin.cases current (fun l => prev l) i

end E138Regularity.Higher
