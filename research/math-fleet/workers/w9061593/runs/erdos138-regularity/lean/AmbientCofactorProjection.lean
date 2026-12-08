import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- Remove one actual integer normal relation after a bounded-denominator
step. Both the input and the integer correction lie in every old kernel,
so the new vector lies in the old subspace intersected with the new kernel. -/
theorem ambient_cofactor_exact_projection {ι : Type*}
    (V : Submodule ℝ (ι → ℝ)) (normal : (ι → ℝ) →ₗ[ℝ] ℝ)
    (u : ι → ℝ) (v : ι → ℤ) (q g s : ℕ) (a : ℤ)
    (inside : u ∈ V) (old : (fun i => (v i:ℝ)) ∈ V)
    (height : normal (fun i => (v i:ℝ))=(g:ℝ)) :
    let b := q*g
    let w := fun i => (v i:ℝ)
    let raw := (b:ℝ)^(s+1) • u - ((b:ℝ)^s*(a:ℝ)) • w
    let t := (b:ℝ)^s*((q:ℝ)*normal u-(a:ℝ))
    let child := raw-t • w
    child ∈ V ⊓ LinearMap.ker normal ∧
      ∀ i, raw i-child i=t*(v i:ℝ) := by
  intro b w raw t child
  have place : raw ∈ V := V.sub_mem (V.smul_mem _ inside) (V.smul_mem _ old)
  refine ⟨⟨V.sub_mem place (V.smul_mem _ old),?_⟩,?_⟩
  · apply LinearMap.mem_ker.mpr
    change normal ((b:ℝ)^(s+1) • u-((b:ℝ)^s*(a:ℝ)) • w-t • w)=0
    rw [map_sub,map_sub,map_smul,map_smul,map_smul]
    change (b:ℝ)^(s+1)*normal u-((b:ℝ)^s*(a:ℝ))*normal w-t*normal w=0
    have val : normal w=(g:ℝ) := height
    rw [val,pow_succ]
    dsimp only [t,b]
    push_cast
    ring
  · intro i
    change raw i-(raw i-t*(v i:ℝ))=t*(v i:ℝ)
    ring

/-- The child only needs an ambient integer approximant. Its integer
need not belong to the child subspace. Every lifted coordinate has the
explicit integer correction furnished by the cofactor vector. -/
theorem ambient_cofactor_lifts_integer_hit {ι : Type*}
    (u v' : ι → ℝ) (v : ι → ℤ) (b n s : ℕ) (a : ℤ) (t E R : ℝ)
    (construction : ∀ i, (b:ℝ)^(s+1)*u i-
      ((b:ℝ)^s*(a:ℝ))*(v i:ℝ)-v' i=t*(v i:ℝ))
    (budget : ∀ i, (n:ℝ)^(s+1)*|t*(v i:ℝ)|≤E)
    (z : ι → ℤ) (hit : ∀ i, |(n:ℝ)^(s+1)*v' i-(z i:ℝ)|≤R) :
    ∃ Z : ι → ℤ, ∀ i, |((b*n:ℕ):ℝ)^(s+1)*u i-(Z i:ℝ)|≤R+E := by
  let Z := fun i => z i+(n:ℤ)^(s+1)*(b:ℤ)^s*a*v i
  refine ⟨Z,?_⟩
  intro i
  have eq : ((b*n:ℕ):ℝ)^(s+1)*u i-(Z i:ℝ)=
      ((n:ℝ)^(s+1)*v' i-(z i:ℝ))+(n:ℝ)^(s+1)*(t*(v i:ℝ)) := by
    rw [←construction i]
    dsimp only [Z]
    push_cast
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)^(s+1))]
  exact add_le_add (hit i) (budget i)

end E138Regularity.Higher
