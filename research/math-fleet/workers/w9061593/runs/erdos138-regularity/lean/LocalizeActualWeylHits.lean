import DenseOriginalWeylAmplification
import Mathlib.Combinatorics.Pigeonhole

namespace E138Regularity.Higher
open Finset

/-- Localize a dense set of genuine Weyl hits to an interval of
prescribed shorter length. Recenter at an actual hit; the translation
then costs only a factor two in the residual. -/
theorem localize_actual_weyl_hits (S : Finset ℕ) (N L : ℕ) (β ε ρ : ℝ)
    (lp : 0<L) (fit : L≤N) (rp : 0<ρ) (bounded : ∀ h ∈ S, h<N)
    (density : ρ*(N:ℝ)≤S.card) (hits : ∀ h ∈ S, ∃ z : ℤ, |(h:ℝ)*β-(z:ℝ)|≤ε) :
    ∃ h₀ ∈ S, ∃ R : Finset ℕ, (ρ/2)*(L:ℝ)≤R.card ∧ ∀ j ∈ R,
      j<L ∧ h₀+j ∈ S ∧ ∃ z : ℤ, |(j:ℝ)*β-(z:ℝ)|≤2*ε := by
  classical
  let m := N/L+1
  let T := range m
  have maps (h) (hh : h ∈ S) : h/L ∈ T :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (bounded h hh).le))
  have length : m*L≤2*N := by
    have h := Nat.div_mul_le_self N L
    dsimp only [m]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have real : (m:ℝ)*L≤2*N := by exact_mod_cast length
  have mass : T.card • ((ρ/2)*(L:ℝ))≤(S.card:ℝ) := by
    have h := mul_le_mul_of_nonneg_left real rp.le
    simp only [T,card_range,nsmul_eq_mul]
    nlinarith only [h,density]
  have tn : T.Nonempty := ⟨0,mem_range.mpr (Nat.zero_lt_succ (N/L))⟩
  obtain ⟨i,_,good⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps tn mass
  let E := S.filter (fun h => h/L=i)
  have nonempty : E.Nonempty := by
    apply card_pos.mp
    have pos : (0:ℝ)<(E.card:ℝ) :=
      lt_of_lt_of_le (mul_pos (by positivity) (by exact_mod_cast lp)) good
    exact_mod_cast pos
  let h₀ := E.min' nonempty
  have origin : h₀ ∈ E := min'_mem E nonempty
  obtain ⟨hbase,box⟩ := mem_filter.mp origin
  obtain ⟨z₀,atBase⟩ := hits h₀ hbase
  let R := E.image (fun x => x-h₀)
  have inj : Set.InjOn (fun x => x-h₀) (E:Set ℕ) := by
    intro x hx y hy eq
    change x-h₀=y-h₀ at eq
    have lx : h₀≤x := min'_le E x hx
    have ly : h₀≤y := min'_le E y hy
    omega
  have count : R.card=E.card := card_image_of_injOn inj
  refine ⟨h₀,hbase,R,by rw [count]; exact good,?_⟩
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  obtain ⟨hs,cell⟩ := mem_filter.mp hx
  have prior : h₀≤x := min'_le E x hx
  have span : x-h₀<L := by
    have a := Nat.mod_add_div x L
    have b := Nat.mod_add_div h₀ L
    have small := Nat.mod_lt x lp
    rw [cell] at a
    rw [box] at b
    omega
  obtain ⟨z,hit⟩ := hits x hs
  refine ⟨span,by convert hs using 1 <;> omega,z-z₀,?_⟩
  calc
    _ = |((x:ℝ)*β-(z:ℝ))-((h₀:ℝ)*β-(z₀:ℝ))| := by
      rw [Nat.cast_sub prior,Int.cast_sub]
      congr 1
      ring
    _ ≤ |(x:ℝ)*β-(z:ℝ)|+|(h₀:ℝ)*β-(z₀:ℝ)| := abs_sub _ _
    _ ≤ 2*ε := by linarith only [hit,atBase]

end E138Regularity.Higher
