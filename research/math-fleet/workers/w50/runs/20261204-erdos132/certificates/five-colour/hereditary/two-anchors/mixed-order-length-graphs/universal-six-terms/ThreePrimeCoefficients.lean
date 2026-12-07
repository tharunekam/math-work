import Mathlib.Tactic

namespace Erdos132.ThreePrimeCoefficients

structure Four (F : Type*) where
  c0 : F
  c1 : F
  c2 : F
  c3 : F

def scale {F : Type*} [Field F] (l : F) (v : Four F) : Four F :=
  ⟨l*v.c0,l*v.c1,l*v.c2,l*v.c3⟩

/-- Multiplication by A^j in the basis 1,A,A²,A³, with τ=A⁴. -/
def rotate {F : Type*} [Field F] (t : F) (j : Fin 4) (v : Four F) : Four F :=
  match j.val with
  | 0 => v
  | 1 => ⟨t*v.c3,v.c0,v.c1,v.c2⟩
  | 2 => ⟨t*v.c2,t*v.c3,v.c0,v.c1⟩
  | _ => ⟨t*v.c1,t*v.c2,t*v.c3,v.c0⟩

def eval {F K : Type*} [Field F] [Field K] (i : F →+* K) (A : K) (v : Four F) : K :=
  i v.c0+i v.c1*A+i v.c2*A^2+i v.c3*A^3

theorem eval_scale {F K : Type*} [Field F] [Field K] (i : F →+* K)
    (A : K) (l : F) (v : Four F) : eval i A (scale l v) = i l*eval i A v := by
  simp only [eval,scale,map_mul]
  ring

theorem eval_rotate {F K : Type*} [Field F] [Field K] (i : F →+* K)
    (A : K) (t : F) (hA : A^4=i t) (j : Fin 4) (v : Four F) :
    eval i A (rotate t j v)=A^j.val*eval i A v := by
  fin_cases j <;> simp [rotate,eval,← hA] <;> ring

theorem three_term_slots {F : Type*} [Field F] (u v l t : F) (u0 : u≠0) (t0 : t≠0)
    (j : Fin 4)
    (h : (⟨u,1,-1,0⟩ : Four F)=scale l (rotate t j ⟨v,0,-1/t,1/t⟩)) : u = -1 := by
  fin_cases j
  · have eq := congrArg Four.c1 h
    simp [scale,rotate] at eq
  · have eq := congrArg Four.c2 h
    simp [scale,rotate] at eq
  · have a := congrArg Four.c0 h
    have b := congrArg Four.c1 h
    have uprod : t*(-1/t)=-1 := by field_simp [t0]
    have oprod : t*(1/t)=1 := by field_simp [t0]
    have a' : u = -l := by simpa [scale,rotate,uprod] using a
    have b' : 1=l := by simpa [scale,rotate,oprod] using b
    linear_combination a'+b'
  · have eq := congrArg Four.c0 h
    simp [scale,rotate] at eq
    exact (u0 eq).elim

theorem four_term_slots {F : Type*} [Field F] (s t l : F) (s0 : s≠0) (s1 : s≠1) (t0 : t≠0)
    (j : Fin 4) (h : (⟨-s,1,-1,1⟩ : Four F)=scale l (rotate t j ⟨-1/s,1/t,-1/t,1/t⟩)) :
    t=s^2 ∨ t=s := by
  fin_cases j
  · left
    have a := congrArg Four.c0 h
    have b := congrArg Four.c1 h
    change -s = l*(-1/s) at a
    change 1 = l*(1/t) at b
    have sa : s^2=l := calc
      s^2 = -((-s)*s) := by ring
      _ = -((l*(-1/s))*s) := by rw [← a]
      _ = l := by field_simp [s0]
    have tb : t=l := calc
      t = 1*t := by ring
      _ = (l*(1/t))*t := by rw [← b]
      _ = l := by field_simp [t0]
    exact tb.trans sa.symm
  · right
    have a := congrArg Four.c0 h
    have b := congrArg Four.c2 h
    have oprod : t*(1/t)=1 := by field_simp [t0]
    have a' : -s=l := by simpa [scale,rotate,oprod] using a
    change -1=l*(1/t) at b
    have tb : -t = l := calc
      -t = (-1)*t := by ring
      _ = (l*(1/t))*t := by rw [← b]
      _ = l := by field_simp [t0]
    linear_combination a'-tb
  · have a := congrArg Four.c0 h
    have b := congrArg Four.c1 h
    have nprod : t*(-1/t)=-1 := by field_simp [t0]
    have oprod : t*(1/t)=1 := by field_simp [t0]
    have a' : -s=-l := by simpa [scale,rotate,nprod,oprod] using a
    have b' : 1=l := by simpa [scale,rotate,nprod,oprod] using b
    exact (s1 (by linear_combination -a'-b')).elim
  · have a := congrArg Four.c0 h
    have b := congrArg Four.c1 h
    have nprod : t*(-1/t)=-1 := by field_simp [t0]
    have oprod : t*(1/t)=1 := by field_simp [t0]
    have a' : -s=l := by simpa [scale,rotate,nprod,oprod] using a
    have b' : 1=-l := by simpa [scale,rotate,nprod,oprod] using b
    exact (s1 (by linear_combination -a'-b')).elim

theorem reciprocal_three_terms {F K : Type*} [Field F] [Field K] (i : F →+* K)
    (A : K) (u v l t : F) (u0 : u≠0) (t0 : t≠0) (hA : A^4=i t)
    (indep : Function.Injective (eval i A)) (j : Fin 4)
    (eqn : eval i A ⟨u,1,-1,0⟩=i l*A^j.val*eval i A ⟨v,0,-1/t,1/t⟩) : u = -1 := by
  apply three_term_slots u v l t u0 t0 j
  apply indep
  rw [eval_scale,eval_rotate i A t hA]
  simpa [mul_assoc] using eqn

theorem reciprocal_four_terms {F K : Type*} [Field F] [Field K] (i : F →+* K)
    (A : K) (s l t : F) (s0 : s≠0) (s1 : s≠1) (t0 : t≠0) (hA : A^4=i t)
    (indep : Function.Injective (eval i A)) (j : Fin 4)
    (eqn : eval i A ⟨-s,1,-1,1⟩=i l*A^j.val*eval i A ⟨-1/s,1/t,-1/t,1/t⟩) :
    t=s^2 ∨ t=s := by
  apply four_term_slots s t l s0 s1 t0 j
  apply indep
  rw [eval_scale,eval_rotate i A t hA]
  simpa [mul_assoc] using eqn

#print axioms reciprocal_three_terms
#print axioms reciprocal_four_terms
end Erdos132.ThreePrimeCoefficients
