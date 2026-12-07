import DiamondIndependent
import DiamondBalanced

namespace Erdos132.DiamondBalanced
open Finset
open scoped Classical

/-- Cyclotomic doubling with the zero central coefficient preserved.
The coordinate lift is the pre-existing `DiamondSemilinear.lift`. -/
private theorem homogeneous {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (coprime : Nat.Coprime 2 m) (small : 2<m) (B C E H : ℂ) (en:E≠0) :
    ∃B' C' E' H' : ℂ,E'≠0 ∧ ∀x y : ℂ,x^m=1 → y^m=1 →
      DiamondPhysical.diamond 0 B C E H x y=0 →
      DiamondPhysical.diamond 0 B' C' E' H' (x^2) (y^2)=0 := by
  classical
  let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have int : IsIntegral ℚ ζ := (prim.isIntegral (NeZero.pos m)).tower_top
  letI cyc : IsCyclotomicExtension {m} ℚ K := by
    change IsCyclotomicExtension {m} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic]
    exact prim.adjoin_isCyclotomicExtension ℚ
  letI fin : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  letI nf : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨σ,action⟩ := TraceGalois.exists_power m 2 K coprime small
  obtain ⟨f,inj,scalar⟩ := DiamondSemilinear.lift K σ
  have scaled (z x : ℂ) (root : x^m=1) : f (z*x)=f z*x^2 := by
    have member : x∈K := by
      obtain ⟨i,_,rfl⟩ := prim.eq_pow_of_pow_eq_one root
      exact K.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) i
    let X : K := ⟨x,member⟩
    have xr : X^m=1 := by
      apply (algebraMap K ℂ).injective
      rw [map_pow,map_one]
      exact root
    have acted : ((σ X : K) : ℂ)=x^2 := by
      rw [action X xr]
      exact map_pow (algebraMap K ℂ) X 2
    calc
      f (z*x)=f ((X : ℂ)*z) := congrArg f (mul_comm z x)
      _=((σ X : K) : ℂ)*f z := scalar X z
      _=f z*x^2 := by rw [acted,mul_comm]
  have divided (z x : ℂ) (root : x^m=1) : f (z/x)=f z/x^2 := by
    have invRoot : (x⁻¹)^m=1 := by rw [inv_pow,root,inv_one]
    simpa only [div_eq_mul_inv,inv_pow] using scaled z x⁻¹ invRoot
  refine ⟨f B,f C,f E,f H,(fun eq => en (inj (eq.trans f.map_zero.symm))),?_⟩
  intro x y xr yr eq
  have map := congrArg f eq
  simpa only [DiamondPhysical.diamond,map_add,map_zero,scaled B x xr,divided C x xr,
    scaled E y yr,divided H y yr] using map

/-- Four ordered offsets suffice if the two radius pairs have the
same sum of squared radii but different products. -/
theorem four {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (odd : Nat.Coprime 2 m) (small : 2<m) (S : Finset (ℂ×ℂ)) (b c e h : ℂ)
    (bn : b≠0) (cn : c≠0) (en : e≠0) (hn : h≠0) (diff : b*c≠e*h)
    (roots : ∀p∈S,p.1^m=1 ∧ p.2^m=1)
    (first : ∀p∈S,DiamondPhysical.diamond 0 b c e h p.1 p.2=0) : S.card≤4 := by
  classical
  let f (p : ℂ×ℂ) := (p.1^2,p.2^2)
  have inj : (↑S : Set (ℂ×ℂ)).InjOn f := by
    intro p hp q hq eq
    exact Prod.ext (square_injective odd (roots p hp).1 (roots q hq).1 (congrArg Prod.fst eq))
      (square_injective odd (roots p hp).2 (roots q hq).2 (congrArg Prod.snd eq))
  have nn (w : ℂ) (wr : w^m=1) : w≠0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m)] at wr
    exact zero_ne_one wr
  obtain ⟨B,C,E,H,EN,transform⟩ := homogeneous prim odd small b c e h en
  rw [←card_image_of_injOn inj]
  apply DiamondIndependent.four _ (2*(b*c-e*h)) (b^2) (c^2) (-e^2) (-h^2) B C E H
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr diff)) (pow_ne_zero _ bn) (pow_ne_zero _ cn)
    (neg_ne_zero.mpr (pow_ne_zero _ en)) (neg_ne_zero.mpr (pow_ne_zero _ hn)) (Or.inl EN)
  · intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact ⟨pow_ne_zero _ (nn _ (roots p hp).1),pow_ne_zero _ (nn _ (roots p hp).2)⟩
  · intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact new_diamond _ _ _ _ _ _ (nn _ (roots p hp).1) (nn _ (roots p hp).2) (first p hp)
  · intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact transform _ _ (roots p hp).1 (roots p hp).2 (first p hp)

end Erdos132.DiamondBalanced
#print axioms Erdos132.DiamondBalanced.four
