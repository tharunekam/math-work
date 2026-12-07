import ManyDistinctCommonSections

namespace E138Regularity.Higher
open Finset
open scoped BigOperators
open Classical

/-- The common domain of r different sections of any dense incidence
relation has the indicated falling-factorial density. In particular,
every column retained for the rectangle is incident to every selected
row; the sections are indexed by a genuine r-element set. -/
theorem dense_many_common_sections {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq Y] (N : X → Finset Y) {β : ℝ} (pos : 0<β)
    (mass : β*(Fintype.card X:ℝ)*(Fintype.card Y:ℝ) ≤ ∑ x:X, ((N x).card:ℝ))
    (s r : ℕ) (cap : s≤Fintype.card Y) (cut : (s:ℝ)≤β/2*(Fintype.card Y:ℝ)) (hr : r≤s) :
    ∃ (T : Finset Y) (U : Finset X), T.card=r ∧ U.Nonempty ∧
      (β/2*(Fintype.card X:ℝ))*(s.descFactorial r:ℝ) ≤ U.card*((Fintype.card Y).descFactorial r:ℝ) ∧
      ∀ x∈U, T⊆N x := by
  classical
  let H := univ.filter (fun x:X => s≤(N x).card)
  let nx : ℝ := Fintype.card X
  let ny : ℝ := Fintype.card Y
  have xp : 0<nx := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card X)
  have yp : 0<ny := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Y)
  have bar (x : X) : ((N x).card:ℝ) ≤ β/2*ny+(if x∈H then 1 else 0)*ny := by
    by_cases hx : x∈H
    · rw [if_pos hx,one_mul]
      exact (show ((N x).card:ℝ) ≤ ny by exact_mod_cast card_le_univ (N x)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) yp.le))
    · rw [if_neg hx,zero_mul,add_zero]
      have less : (N x).card<s := lt_of_not_ge (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
      exact (show ((N x).card:ℝ) ≤ s by exact_mod_cast less.le).trans cut
  have hb : (∑ x : X, if x∈H then (1:ℝ) else 0)=(H.card:ℝ) := by simp [Finset.sum_boole]
  have tot := Finset.sum_le_sum (s:=univ) (fun x _ => bar x)
  rw [sum_add_distrib,← sum_mul,hb] at tot
  simp only [sum_const,card_univ,nsmul_eq_mul] at tot
  have popular : β/2*nx ≤ H.card := by
    by_contra! smaller
    have contradiction := mul_lt_mul_of_pos_right smaller yp
    change β*nx*ny ≤ ∑ x:X, ((N x).card:ℝ) at mass
    change (∑ x:X, ((N x).card:ℝ)) ≤ nx*(β/2*ny)+(H.card:ℝ)*ny at tot
    linarith only [mass,tot,contradiction]
  obtain ⟨T,U,num,_,lower,all⟩ := many_distinct_common_sections H N s cap
    (fun x hx => (mem_filter.mp hx).2) r hr
  have lower' : (H.card:ℝ)*(s.descFactorial r:ℝ) ≤ U.card*((Fintype.card Y).descFactorial r:ℝ) :=
    by exact_mod_cast lower
  have bound := (mul_le_mul_of_nonneg_right popular (Nat.cast_nonneg (s.descFactorial r))).trans lower'
  have sd : 0 < (s.descFactorial r:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hr
  have right := lt_of_lt_of_le (mul_pos (mul_pos (by positivity : 0<β/2) xp) sd) bound
  have nonempty : U.Nonempty := by
    by_contra empty
    have e : U=∅ := Finset.not_nonempty_iff_eq_empty.mp empty
    simp [e] at right
  exact ⟨T,U,num,nonempty,bound,all⟩

end E138Regularity.Higher
