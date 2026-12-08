import DenseOriginalWeylAmplification
import Mathlib.Combinatorics.Pigeonhole

namespace E138Regularity.Higher
open Finset

/-- The bounded denominators of the actual large derivative shifts
can depend on the shift. One true denominator fiber has enough hits
to gain a further full interval power in its rational error. -/
theorem amplify_varying_original_weyl_denominators (S : Finset ℕ) (N Q : ℕ)
    (d : ℕ → ℕ) (θ ε σ : ℝ) (qp : 0<Q) (bounded : ∀ h ∈ S, h<N)
    (range_d : ∀ h ∈ S, 0<d h ∧ d h≤Q) (sp : 0<σ) (su : σ≤1) (ep : 0≤ε)
    (mass : (Q:ℝ)*σ*N≤S.card) (size : 20≤σ^2*(N:ℝ))
    (noWrap : (N:ℝ)*(2*ε)<1/2)
    (hits : ∀ h ∈ S, ∃ z : ℤ, |(d h:ℝ)*(h:ℝ)*θ-(z:ℝ)|≤ε) :
    ∃ u : ℕ, ∃ z : ℤ, 0<u ∧ (u:ℝ)*σ≤5*Q ∧
      (σ^2*(N:ℝ))*|(u:ℝ)*θ-(z:ℝ)|≤40*ε := by
  classical
  let f := fun h => d h-1
  have rangeF (h) (hh : h ∈ S) : f h ∈ range Q := by
    obtain ⟨hp,cap⟩ := range_d h hh
    apply mem_range.mpr
    dsimp only [f]
    omega
  have ne : (range Q).Nonempty := ⟨0,mem_range.mpr qp⟩
  have sum : (range Q).card • (σ*(N:ℝ))≤(S.card:ℝ) := by
    simpa only [card_range,nsmul_eq_mul,mul_assoc] using mass
  obtain ⟨y,hy,many⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to rangeF ne sum
  let R := S.filter (fun h => f h=y)
  have small : y+1≤Q := by have h := mem_range.mp hy; omega
  have get (h) (hh : h ∈ R) : h ∈ S ∧ d h=y+1 := by
    obtain ⟨hs,atY⟩ := mem_filter.mp hh
    obtain ⟨hp,_⟩ := range_d h hs
    dsimp only [f] at atY
    exact ⟨hs,by omega⟩
  let β := ((y+1:ℕ):ℝ)*θ
  have fixed (h) (hh : h ∈ R) : ∃ z : ℤ, |(h:ℝ)*β-(z:ℝ)|≤ε := by
    obtain ⟨hs,eq⟩ := get h hh
    obtain ⟨z,hz⟩ := hits h hs
    refine ⟨z,?_⟩
    rw [eq] at hz
    simpa only [β,mul_assoc,mul_comm,mul_left_comm] using hz
  obtain ⟨t,z,tp,cap,acc⟩ := dense_original_weyl_amplification R N β ε σ
    (fun h hh => bounded h (get h hh).1) sp su ep many size noWrap fixed
  refine ⟨(y+1)*t,z,Nat.mul_pos (Nat.succ_pos _) tp,?_,?_⟩
  · have mult := mul_le_mul_of_nonneg_left cap (by positivity : 0≤((y+1:ℕ):ℝ))
    have bound : ((y+1:ℕ):ℝ)≤Q := by exact_mod_cast small
    push_cast at mult bound ⊢
    nlinarith only [mult,bound]
  · simpa only [Nat.cast_mul,β,mul_comm,mul_left_comm,mul_assoc] using acc

end E138Regularity.Higher
