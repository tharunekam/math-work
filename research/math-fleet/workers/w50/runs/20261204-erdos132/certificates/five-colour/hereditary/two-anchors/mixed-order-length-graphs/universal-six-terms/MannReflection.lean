import MannThreeFibers

open Finset
open scoped BigOperators ComplexConjugate Classical

namespace Erdos132.StarReflection
open Erdos132.ThreeFibers

def left (b q : ℂ) : Fin 3 → ℂ := ![1,-b,-q]
def right (b q eta : ℂ) : Fin 3 → ℂ := ![eta,-eta/b,-eta/q]

private theorem conj_inv {u : ℂ} (h : ‖u‖=1) : conj u=u⁻¹ := by
  have nz : u≠0 := by intro bad; simpa [bad] using h
  apply mul_left_cancel₀ nz
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one,mul_inv_cancel₀ nz]

theorem reflect {b q eta : ℂ} (hb : ‖b‖=1) (hq : ‖q‖=1) (i : Fin 3) :
    right b q eta i=eta*conj (left b q i) := by
  fin_cases i <;> simp [right,left,conj_inv hb,conj_inv hq,div_eq_mul_inv]

private theorem regular_right {b q eta : ℂ} (hb : ‖b‖=1) (hq : ‖q‖=1) (he : ‖eta‖=1)
    (reg : Regular (left b q)) : Regular (right b q eta) := by
  have en : eta≠0 := by intro bad; simpa [bad] using he
  constructor
  · intro i
    rw [reflect hb hq,norm_mul,he,one_mul,Complex.norm_conj,reg.1]
  · intro i j ij
    have eq : right b q eta i + right b q eta j = eta*conj (left b q i + left b q j) := by
      rw [reflect hb hq,reflect hb hq,map_add,mul_add]
    rw [eq]
    obtain ⟨nonzero,other⟩ := reg.2 i j ij
    constructor
    · apply mul_ne_zero en
      intro nz
      apply nonzero
      apply (starRingEnd ℂ).injective
      simpa using nz
    · simpa [norm_mul,he,Complex.norm_conj] using other

private theorem varies_right {b q eta : ℂ} (hb : ‖b‖=1) (hq : ‖q‖=1)
    (en : eta≠0) (varies : Varies (left b q)) : Varies (right b q eta) := by
  obtain ⟨i,j,distinct⟩ := varies
  refine ⟨i,j,fun eq => distinct ?_⟩
  rw [reflect hb hq,reflect hb hq,mul_pow,mul_pow] at eq
  have h := mul_left_cancel₀ (pow_ne_zero 30 en) eq
  apply (starRingEnd ℂ).injective
  simpa only [map_pow] using h

private theorem fixed_options {b q eta : ℂ} (nzB : b≠0) (nzQ : q≠0)
    (notB : b≠-1) (notQ : q≠-1) (neq : b≠q) (b2 : b^2≠1) (q2 : q^2≠1)
    (matchAll : ∀ i,∃ j,left b q i = right b q eta j) :
    b*q=1 ∨ b^2 = -q ∨ q^2 = -b := by
  have opts (i : Fin 3) : left b q i=eta ∨ left b q i=-eta/b ∨ left b q i=-eta/q := by
    obtain ⟨j,h⟩ := matchAll i
    fin_cases j
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have zero : (1:ℂ)=eta ∨ (1:ℂ)=-eta/b ∨ (1:ℂ)=-eta/q := opts 0
  have one : -b=eta ∨ -b=-eta/b ∨ -b=-eta/q := opts 1
  have two : -q=eta ∨ -q=-eta/b ∨ -q=-eta/q := opts 2
  rcases zero with e|e|e
  · subst eta
    rcases one with h|h|h
    · exact (notB (by linear_combination -h)).elim
    · exact (b2 (by linear_combination -((div_eq_iff nzB).mp h))).elim
    · exact .inl (by linear_combination -((div_eq_iff nzQ).mp h))
  · have t : eta = -b := by linear_combination (div_eq_iff nzB).mp e
    rw [t] at two
    rcases two with h|h|h
    · exact (neq (by linear_combination h)).elim
    · rw [neg_neg,div_self nzB] at h
      exact (notQ (by linear_combination -h)).elim
    · exact .inr (.inr (by linear_combination -((div_eq_iff nzQ).mp h)))
  · have t : eta = -q := by linear_combination (div_eq_iff nzQ).mp e
    rw [t] at one
    rcases one with h|h|h
    · exact (neq (by linear_combination -h)).elim
    · exact .inr (.inl (by linear_combination -((div_eq_iff nzB).mp h)))
    · rw [neg_neg,div_self nzQ] at h
      exact (notB (by linear_combination -h)).elim

/-- Algebraic form of the six-term star step. If two of the three left tags
are distinct, reflection pairs the actual rays. Otherwise both b and q are
thirtieth roots. The strict angular corollary excludes the two negative
square alternatives. -/
theorem dichotomy {n : ℕ} (hn : 0<n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (b q eta : ℂ) (hb : ‖b‖=1) (hq : ‖q‖=1) (he : ‖eta‖=1)
    (reg : Regular (left b q)) (lh : ∀ i,(left b q i)^n=1)
    (rh : ∀ i,(right b q eta i)^n=1) (eq : (∑ i,left b q i)=∑ j,right b q eta j)
    (notB : b≠-1) (notQ : q≠-1) (neq : b≠q) (b2 : b^2≠1) (q2 : q^2≠1) :
    (b^30=1 ∧ q^30=1) ∨ b*q=1 ∨ b^2 = -q ∨ q^2 = -b := by
  by_cases lv : Varies (left b q)
  · have nb : b≠0 := by intro e; simpa [e] using hb
    have nq : q≠0 := by intro e; simpa [e] using hq
    have en : eta≠0 := by intro e; simpa [e] using he
    exact .inr (fixed_options nb nq notB notQ neq b2 q2
      (matches_of_rational_relation hn hz _ _ lh rh lv (varies_right hb hq en lv)
        reg (regular_right hb hq he reg) eq))
  · unfold Varies at lv
    push_neg at lv
    exact .inl ⟨by simpa [left] using lv 1 0, by simpa [left] using lv 2 0⟩

end Erdos132.StarReflection

#print axioms Erdos132.StarReflection.dichotomy
