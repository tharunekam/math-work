import PhysicalBoxAverage

namespace E138Regularity.Higher
open Finset Complex
open scoped BigOperators ComplexConjugate

private theorem iter_conj_real (r:ℕ) (a:ℝ) : ((fun z:ℂ=>conj z)^[r]) (a:ℂ)=(a:ℂ) := by
  induction r with
  | zero=>rfl
  | succ r ih=>simp only [Function.iterate_succ_apply',ih,Complex.conj_ofReal]

/-- The reflected, complex-valued physical cube is exactly the original
real Boolean cube on a real signal. -/
theorem real_physical_mean {m:ℕ} {G:Type*} [AddCommGroup G] [Fintype G] (f:G→ℝ) :
    (𝔼 x:G,𝔼 h:Fin m→G,physicalCubeProduct (fun (_:Fin m→Bool) z=>(f z:ℂ)) x h)=
      ((𝔼 x:G,𝔼 h:Fin m→G,∏ w:Fin m→Bool,f (x+∑i,if w i then h i else 0):ℝ):ℂ) := by
  simp only [physicalCubeProduct,signed_product_as_univ,physicalCubeVertex,iter_conj_real,
    Complex.ofReal_expect,Complex.ofReal_prod]

end E138Regularity.Higher
