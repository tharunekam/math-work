import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace W91.SidonSignCorrelation

/-- A shift of a finite sign word disagrees in an even number of places.
This formulation gives the resulting congruence by an explicit integer witness. -/
theorem correlation_mod_four {G : Type*} [Fintype G] [AddCommGroup G]
    (ε : G → ℤ) (hs : ∀ x, ε x = 1 ∨ ε x = -1) (a : G) :
    ∃ k : ℤ, (∑ x : G, ε x * ε (x+a)) = (Fintype.card G : ℤ) + 4*k := by
  classical
  let d : G → ℤ := fun x => if ε x = 1 then 0 else 1
  have hv (x : G) : ε x = 1 - 2*d x := by
    rcases hs x with hp | hn
    · norm_num [d,hp]
    · norm_num [d,hn]
  have hshift : (∑ x : G, d (x+a)) = ∑ x : G, d x := (Equiv.addRight a).sum_comp d
  refine ⟨(∑ x : G, d x * d (x+a)) - ∑ x : G, d x, ?_⟩
  calc
    _ = ∑ x : G, (1 - 2*d x - 2*d (x+a) + 4*(d x * d (x+a))) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hv x,hv (x+a)]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hshift,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      ring

/-- A nontrivial finite group's normalized sign word can equal its own
autocorrelation at every nonzero shift only in the order-three case. -/
theorem order_of_self_correlation {G : Type*} [Fintype G] [AddCommGroup G] [Nontrivial G]
    (ε : G → ℤ) (hs : ∀ x, ε x = 1 ∨ ε x = -1) (hzero : ε 0 = 1)
    (hc : ∀ a : G, a ≠ 0 → (∑ x : G, ε x * ε (x+a)) = ε a) :
    Fintype.card G = 3 := by
  classical
  obtain ⟨r,hr⟩ := exists_ne (0 : G)
  have hsame (x : G) (hx : x ≠ 0) : ε x = ε r := by
    obtain ⟨u,hu⟩ := correlation_mod_four ε hs x
    obtain ⟨v,hv⟩ := correlation_mod_four ε hs r
    rw [hc x hx] at hu
    rw [hc r hr] at hv
    rcases hs x with h | h <;> rcases hs r with h' | h' <;> omega
  rcases hs r with hpos | hneg
  · have hall (x : G) : ε x = 1 := by
      by_cases hx : x = 0
      · simpa only [hx] using hzero
      · exact (hsame x hx).trans hpos
    have hsum := hc r hr
    simp [hall] at hsum
    have htwo : 2 ≤ Fintype.card G := by
      have hle := Finset.card_le_card (Finset.subset_univ ({(0 : G), r} : Finset G))
      simpa [hr.symm] using hle
    omega
  · have hminus (x : G) (hx : x ≠ 0) : ε x = -1 := (hsame x hx).trans hneg
    have expand (x : G) : ε x * ε (x+r) =
        1 - (if x = 0 then 2 else 0) - (if x = -r then 2 else 0) := by
      by_cases hx : x = 0
      · subst x
        have hn : (0 : G) ≠ -r := (neg_ne_zero.mpr hr).symm
        norm_num [hzero,hneg,hn]
      by_cases hn : x = -r
      · subst x
        have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
        norm_num [hminus (-r) hnr,hzero,hnr]
      have hxr : x+r ≠ 0 := by
        intro he
        apply hn
        calc
          x = (x+r)-r := by abel
          _ = -r := by rw [he,zero_sub]
      norm_num [hminus x hx,hminus (x+r) hxr,hx,hn]
    have hsum : (∑ x : G, ε x * ε (x+r)) = (Fintype.card G : ℤ) - 4 := by
      simp only [expand,Finset.sum_sub_distrib]
      simp <;> ring
    have he := hc r hr
    rw [hsum,hneg] at he
    omega

end W91.SidonSignCorrelation
