import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.AbsoluteArtinSchreier
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

theorem asInverse_interior_derivative {x : K} (hx : x≠0) (hy : x+1≠0) :
    x⁻¹+(x+1)⁻¹=(x^2+x)⁻¹ := by
  have hp : x^2+x=x*(x+1) := by ring
  rw [hp]
  apply mul_right_cancel₀ (mul_ne_zero hx hy)
  calc
    (x⁻¹+(x+1)⁻¹)*(x*(x+1))=x⁻¹*x*(x+1)+(x+1)⁻¹*(x+1)*x := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hx,inv_mul_cancel₀ hy,one_mul,one_mul,add_right_comm,
      CharTwo.add_self_eq_zero,zero_add]
    _ = _ := (inv_mul_cancel₀ (mul_ne_zero hx hy)).symm

theorem asInverse_interior_iff {x b : K} (hx : x≠0) (hy : x+1≠0) :
    x⁻¹+(x+1)⁻¹=b ↔ x^2+x=b⁻¹ := by
  rw [asInverse_interior_derivative hx hy]
  constructor
  · intro h
    simpa only [inv_inv] using congrArg (fun z:K=>z⁻¹) h
  · intro h
    rw [h,inv_inv]

theorem as_nonzero_root_interior {x c : K} (hc : c≠0) (hx : x^2+x=c) :
    x≠0 ∧ x+1≠0 := by
  constructor
  · intro h
    apply hc
    simpa [h] using hx.symm
  · intro h
    have h1 : x=1 := CharTwo.add_eq_zero.mp h
    apply hc
    simpa [h1,CharTwo.add_self_eq_zero] using hx.symm

theorem as_quadratic_same_pair {x y : K} (h : x^2+x=y^2+y) :
    x=y ∨ x=y+1 := by
  have hp : (x+y)*(x+y+1)=0 := calc
    (x+y)*(x+y+1) = ((x^2+x)+(y^2+y))+(x*y+x*y) := by ring
    _ = 0 := by rw [h,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add]
  rcases mul_eq_zero.mp hp with e|e
  · exact Or.inl (CharTwo.add_eq_zero.mp e)
  · rw [add_assoc] at e
    exact Or.inr (CharTwo.add_eq_zero.mp e)

theorem asInverse_no_zero_fiber (x : K) : x⁻¹+(x+1)⁻¹≠0 := by
  intro e
  have hi : x⁻¹=(x+1)⁻¹ := CharTwo.add_eq_zero.mp e
  have he : x=x+1 := by simpa only [inv_inv] using congrArg (fun z:K=>z⁻¹) hi
  exact zero_ne_one (add_left_cancel (show x+0=x+1 by rw [add_zero]; exact he))

/-- The boundary pair gives output one, independently of the field degree. -/
theorem asInverse_boundary_pair :
    (0:K)⁻¹+(0+1)⁻¹=1 ∧ (1:K)⁻¹+(1+1)⁻¹=1 := by
  simp [CharTwo.add_self_eq_zero]

/-- At nonzero output, all interior pairs are detected by the single
absolute trace bit. This excludes the exceptional boundary pair by construction. -/
theorem asInverse_exists_interior_iff {m : ℕ} (hm : m≠0) {b : GaloisField 2 m} (hb : b≠0) :
    (∃ x : GaloisField 2 m, x≠0 ∧ x+1≠0 ∧ x⁻¹+(x+1)⁻¹=b) ↔
      asTraceSum m b⁻¹=0 := by
  rw [←galoisField_artinSchreier_iff hm]
  constructor
  · rintro ⟨x,hx,hy,he⟩
    exact ⟨x,(asInverse_interior_iff hx hy).mp he⟩
  · rintro ⟨x,he⟩
    obtain ⟨hx,hy⟩ := as_nonzero_root_interior (inv_ne_zero hb) he
    exact ⟨x,hx,hy,(asInverse_interior_iff hx hy).mpr he⟩

/-- All nonboundary inputs at the requested output are exactly the pair
t,t+1. In particular b=1 contributes this pair in addition to {0,1}
precisely when the subfield trace of one is zero. -/
theorem asInverse_unique_interior_pair {m : ℕ} (hm : m≠0) {b : GaloisField 2 m}
    (hb : b≠0) (htr : asTraceSum m b⁻¹=0) :
    ∃ t : GaloisField 2 m, t≠0 ∧ t+1≠0 ∧ t⁻¹+(t+1)⁻¹=b ∧
      ((t+1)⁻¹+(t+1+1)⁻¹=b) ∧
      ∀ x : GaloisField 2 m, x≠0 → x+1≠0 → x⁻¹+(x+1)⁻¹=b → (x=t ∨ x=t+1) := by
  obtain ⟨t,ht,ht',he⟩ := (asInverse_exists_interior_iff hm hb).mpr htr
  refine ⟨t,ht,ht',he,?_,?_⟩
  · rw [CharTwo.add_cancel_right,add_comm,he]
  · intro x hx hy ex
    exact as_quadratic_same_pair (((asInverse_interior_iff hx hy).mp ex).trans
      ((asInverse_interior_iff ht ht').mp he).symm)

theorem asInverse_exceptional_pair_even {m : ℕ} (hm : m≠0) (hev : Even m) :
    ∃ t : GaloisField 2 m, t≠0 ∧ t+1≠0 ∧ t⁻¹+(t+1)⁻¹=1 := by
  apply (asInverse_exists_interior_iff hm one_ne_zero).mpr
  rw [inv_one]
  obtain ⟨k,hk⟩ := hev
  have hf : (1:GaloisField 2 m)^(2^k)=1 := one_pow _
  simpa only [←hk] using (asTraceSum_double_of_fixed hf)

theorem asInverse_boundary_iff {x b : K} (h : x=0 ∨ x=1) :
    x⁻¹+(x+1)⁻¹=b ↔ b=1 := by
  rcases h with rfl|rfl
  · rw [asInverse_boundary_pair.1,eq_comm]
  · rw [asInverse_boundary_pair.2,eq_comm]

/-- The Artin–Schreier subfield criterion, directly inside the canonical
quadratic extension, avoids choosing an embedding between two GaloisField types. -/
theorem as_exists_fixed_root_iff {m : ℕ} (hm : 0 < m) {c : GaloisField 2 (m+m)}
    (hc : c^(2^m)=c) :
    (∃ y : GaloisField 2 (m+m), y^(2^m)=y ∧ y^2+y=c) ↔ asTraceSum m c=0 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [asTraceSum_artinSchreier,hy]
    exact CharTwo.add_self_eq_zero y
  · intro htr
    obtain ⟨y,hy⟩ := (galoisField_artinSchreier_iff (n:=m+m) (by omega) c).mpr
      (asTraceSum_double_of_fixed hc)
    have hyadd : y^(2^m)+y=0 := by rw [←asTraceSum_artinSchreier,hy,htr]
    exact ⟨y,CharTwo.add_eq_zero.mp hyadd,hy⟩

/-- The interior base pair is produced inside the exact same field as the
circle lifts. Both inputs are Frobenius-fixed and the unique pair at this
output, except for the extra boundary pair at b=1. -/
theorem asInverse_fixed_pair_of_trace_zero {m : ℕ} (hm : 0 < m) {b : GaloisField 2 (m+m)}
    (hb : b≠0) (hfix : b^(2^m)=b) (htr : asTraceSum m b⁻¹=0) :
    ∃ t : GaloisField 2 (m+m), t^(2^m)=t ∧ (t+1)^(2^m)=t+1 ∧ t≠0 ∧ t+1≠0 ∧
      t⁻¹+(t+1)⁻¹=b ∧ ∀ x : GaloisField 2 (m+m),
        x≠0 → x+1≠0 → x⁻¹+(x+1)⁻¹=b → x=t ∨ x=t+1 := by
  have hc : (b⁻¹)^(2^m)=b⁻¹ := by rw [inv_pow,hfix]
  obtain ⟨t,ht,he⟩ := (as_exists_fixed_root_iff hm hc).mpr htr
  obtain ⟨ht0,ht1⟩ := as_nonzero_root_interior (inv_ne_zero hb) he
  refine ⟨t,ht,?_,ht0,ht1,(asInverse_interior_iff ht0 ht1).mpr he,?_⟩
  · rw [add_pow_char_pow,one_pow,ht]
  · intro x hx hy e
    exact as_quadratic_same_pair (((asInverse_interior_iff hx hy).mp e).trans he.symm)

end MathFleet.W23.A401119
