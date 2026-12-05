import Mathlib

namespace MO511399.EightPair

private theorem gap (p u : ℕ) (hu : p ∣ u+1) (hv : p ∣ 8*u+1) : p ∣ 7 := by
  have h : p ∣ 8*(u+1) := dvd_mul_of_dvd_right hu 8
  have h' := Nat.dvd_sub h hv
  rwa [show 8*(u+1)-(8*u+1)=7 by omega] at h'

private theorem forces (p u v w j : ℕ) (_hp : p.Prime)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huo : u.factorization p = 2*j+1) (hnv : ¬ p ∣ v)
    (hs : IsSquare (u*v*w)) : p ∣ w := by
  by_contra hnw
  obtain ⟨k,hk⟩ := hs
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp [hu,hv,hw] at hk
  have hh := congrArg (fun n : ℕ => n.factorization p) hk
  change (u*v*w).factorization p = (k*k).factorization p at hh
  rw [Nat.factorization_mul (mul_ne_zero hu hv) hw, Nat.factorization_mul hu hv,
    Nat.factorization_mul hk0 hk0] at hh
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnv,
    Nat.factorization_eq_zero_of_not_dvd hnw, add_zero, huo] at hh
  omega

/-- Simultaneous marks x and 8x on slopes (1,8,c) force the shared factor to be square. -/
theorem shared_square (c x : ℕ)
    (h₁ : IsSquare ((x+1)*(8*x+1)*(c*x+1)))
    (h₈ : IsSquare ((8*x+1)*(8*(8*x)+1)*(8*(c*x)+1))) : IsSquare (8*x+1) := by
  obtain ⟨s,b,hs,hb,heq,hsf⟩ := Nat.sq_mul_squarefree_of_pos (n:=8*x+1) (by positivity)
  by_cases h : s=1
  · subst s
    exact ⟨b, by simpa [pow_two] using heq.symm⟩
  have seven : Nat.Prime 7 := by decide
  have onlySeven : ∀ p : ℕ, p.Prime → p∣s → p∣7 := by
    intro p hp hps
    by_contra hn
    have hpn : p ∣ 8*x+1 := by
      rw [← heq]
      exact dvd_mul_of_dvd_right hps (b^2)
    have nv : ¬ p ∣ x+1 := fun d => hn (gap p x d hpn)
    have nv' : ¬ p ∣ 8*(8*x)+1 := fun d => hn (gap p (8*x) hpn d)
    have ho : (8*x+1).factorization p = 2*b.factorization p + 1 := by
      rw [← heq, Nat.factorization_mul (pow_ne_zero 2 hb.ne') hs.ne', Nat.factorization_pow]
      simp [Nat.factorization_eq_one_of_squarefree hsf hp hps, two_nsmul, two_mul]
    have hcx := forces p (8*x+1) (x+1) (c*x+1) (b.factorization p)
      hp (by positivity) (by positivity) (by positivity) ho nv (by simpa [mul_comm, mul_left_comm, mul_assoc] using h₁)
    have hcx' := forces p (8*x+1) (8*(8*x)+1) (8*(c*x)+1) (b.factorization p)
      hp (by positivity) (by positivity) (by positivity) ho nv' h₈
    exact hn (gap p (c*x) hcx hcx')
  obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd h
  have eq7 (q : ℕ) (hq : q.Prime) (h7 : q ∣ 7) : q=7 :=
    ((Nat.dvd_prime seven).mp h7).resolve_left hq.ne_one
  have h7s : 7∣s := by rwa [eq7 p hp (onlySeven p hp hps)] at hps
  have hs7 : s=7 := (Nat.Squarefree.ext_iff hsf seven.squarefree).2 (by
    intro q hq
    constructor
    · exact onlySeven q hq
    · intro hq7
      rwa [eq7 q hq hq7])
  subst s
  have impossible : ∀ i j : ZMod 8, i^2*7 ≠ 8*j+1 := by decide +kernel
  exact False.elim (impossible b x (by exact_mod_cast congrArg (fun n : ℕ => (n : ZMod 8)) heq))

/-- The equal-leading-squareclass condition for the x,8x search is incompatible
with the two square marks, uniformly in the integer coefficient and the input. -/
theorem no_matched_ratio_eight (c x : ℕ)
    (h₁ : IsSquare ((x+1)*(8*x+1)*(c*x+1)))
    (h₈ : IsSquare ((8*x+1)*(8*(8*x)+1)*(8*(c*x)+1))) :
    ¬ IsSquare (8*(x+1)*(64*x+1)) := by
  rintro ⟨k,hk⟩
  obtain ⟨b,hb⟩ := shared_square c x h₁ h₈
  have bad : ∀ a b k : ZMod 3, 8*a+1=b*b → 8*(a+1)*(64*a+1)≠k*k := by decide +kernel
  exact bad x b k (by exact_mod_cast congrArg (fun n : ℕ => (n : ZMod 3)) hb)
    (by exact_mod_cast congrArg (fun n : ℕ => (n : ZMod 3)) hk)

end MO511399.EightPair

#print axioms MO511399.EightPair.no_matched_ratio_eight
