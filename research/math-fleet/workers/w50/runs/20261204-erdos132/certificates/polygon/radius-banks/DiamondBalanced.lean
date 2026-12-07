import DiamondEight

namespace Erdos132.DiamondBalanced
open Finset
open scoped Classical

theorem square_injective {m : ℕ} [NeZero m] (odd : Nat.Coprime 2 m)
    {x y : ℂ} (xr : x^m=1) (yr : y^m=1) (eq : x^2=y^2) : x=y := by
  obtain ⟨k,hk⟩ := odd.odd_of_left
  have exponent : 2*k+1=m := by omega
  have reverse (w : ℂ) (wr : w^m=1) : w*(w^2)^k=1 := by
    rw [←pow_mul,←pow_succ',exponent,wr]
  have yn : y≠0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m)] at yr
    exact zero_ne_one yr
  have xrev := reverse x xr
  rw [eq] at xrev
  exact mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ yn)) (xrev.trans (reverse y yr).symm)

/-- Squaring both sides of a homogeneous diamond gives a new
inhomogeneous equation whenever its two amplitude products differ. -/
theorem new_diamond (b c e h x y : ℂ) (xn : x≠0) (yn : y≠0)
    (zero : DiamondPhysical.diamond 0 b c e h x y=0) :
    DiamondPhysical.diamond (2*(b*c-e*h)) (b^2) (c^2) (-e^2) (-h^2) (x^2) (y^2)=0 := by
  unfold DiamondPhysical.diamond at *
  have eq : b*x+c/x= -(e*y+h/y) := by linear_combination zero
  calc
    _=(b*x+c/x)^2-(e*y+h/y)^2 := by field_simp [xn,yn] <;> ring
    _=0 := by rw [eq]; ring

/-- A pair of independent odd grids has eight ordered coincidences
even when the constant vanishes, provided its amplitudes differ. -/
theorem eight {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (odd : Nat.Coprime 2 m) (small : 2<m) (S : Finset (ℂ×ℂ)) (a b c e h : ℂ)
    (bn : b≠0) (cn : c≠0) (en : e≠0) (hn : h≠0)
    (different : a≠0 ∨ b*c≠e*h)
    (roots : ∀p∈S,p.1^m=1 ∧ p.2^m=1)
    (first : ∀p∈S,DiamondPhysical.diamond a b c e h p.1 p.2=0) : S.card≤8 := by
  classical
  by_cases an : a=0
  · subst a
    have prod : b*c≠e*h := different.resolve_left (by simp)
    let f (p : ℂ×ℂ) := (p.1^2,p.2^2)
    have inj : (↑S : Set (ℂ×ℂ)).InjOn f := by
      intro p hp q hq eq
      exact Prod.ext (square_injective odd (roots p hp).1 (roots q hq).1 (congrArg Prod.fst eq))
        (square_injective odd (roots p hp).2 (roots q hq).2 (congrArg Prod.snd eq))
    have nn (w : ℂ) (wr : w^m=1) : w≠0 := by
      rintro rfl
      rw [zero_pow (NeZero.ne m)] at wr
      exact zero_ne_one wr
    have sqroot (w : ℂ) (wr : w^m=1) : (w^2)^m=1 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,wr,one_pow]
    rw [←card_image_of_injOn inj]
    apply DiamondElimination.odd_grid prim odd small _ (2*(b*c-e*h)) (b^2) (c^2) (-e^2) (-h^2)
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr prod)) (pow_ne_zero _ bn) (pow_ne_zero _ cn)
      (neg_ne_zero.mpr (pow_ne_zero _ en)) (neg_ne_zero.mpr (pow_ne_zero _ hn))
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      exact ⟨sqroot _ (roots p hp).1,sqroot _ (roots p hp).2⟩
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      exact new_diamond _ _ _ _ _ _ (nn _ (roots p hp).1) (nn _ (roots p hp).2) (first p hp)
  · exact DiamondElimination.odd_grid prim odd small S a b c e h an bn cn en hn roots first

end Erdos132.DiamondBalanced
#print axioms Erdos132.DiamondBalanced.square_injective
#print axioms Erdos132.DiamondBalanced.new_diamond
#print axioms Erdos132.DiamondBalanced.eight
