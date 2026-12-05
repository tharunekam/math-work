import Init.Data.Int.Lemmas

namespace W122.ChebyshevRunge

theorem squareCompletion (x D T : Int) :
    64*x^2*(x*T+D)*(x*(T^3-3*T)+D) -
      (8*x^2*T^2+4*x*D*T-D^2-12*x^2)^2 =
    (D^2-4*x^2)*(8*x*D*T+36*x^2-D^2) := by grind

theorem pellComparison (x D T : Int) :
    4*(x*T+D)*(x*(T^3-3*T)+D) -
      (T^2-3)*(2*x*T+D)^2 = -D^2*T^2+4*x*D*T+7*D^2 := by grind

private theorem intervalProduct (a b u v : Int) (ha : -u≤a ∧ a≤u)
    (hb : -v≤b ∧ b≤v) : -(u*v)≤a*b ∧ a*b≤u*v := by
  have p := Int.mul_nonneg (by omega : 0≤u+a) (by omega : 0≤v+b)
  have q := Int.mul_nonneg (by omega : 0≤u-a) (by omega : 0≤v-b)
  have r := Int.mul_nonneg (by omega : 0≤u+a) (by omega : 0≤v-b)
  have s := Int.mul_nonneg (by omega : 0≤u-a) (by omega : 0≤v+b)
  grind

private theorem integerGap (v w : Int) (hn : v≠w) (hv : 0≤v) (hw : 0<w) :
    w≤v^2-w^2 ∨ w≤w^2-v^2 := by
  by_cases h : w<v
  · have h₁ := Int.mul_nonneg (by omega : 0≤v-w-1) (by omega : 0≤v+w)
    left
    grind
  · have h₁ := Int.mul_nonneg (by omega : 0≤w-v-1) (by omega : 0≤v+w)
    right
    grind

theorem firstBound (x b c T D y : Int) (hx : 0<x) (ht : 16≤T)
    (hD : D=12-4*x) (hT : T=12*b+4) (hC : T^3-3*T=12*c+4)
    (hy : 0≤y) (hs : y^2=(1+b*x)*(1+c*x)) (h₂ : x≠2) (h₆ : x≠6) :
    T≤1065*x^2 := by
  let L:=x^2
  let W:=8*L*T^2+4*x*D*T-D^2-12*L
  let V:=96*x*y
  let A:=D^2-4*L
  let B:=8*x*D*T+36*L-D^2
  have lp : 0<L := by have h:=Int.mul_pos hx hx; unfold L; grind
  have tp : 0<T := by omega
  have xt := Int.mul_pos hx tp
  have lt' := Int.mul_pos lp tp
  have dd : D^2≤64*L := by
    have h:=Int.mul_nonneg (by omega : 0≤8*x+D) (by omega : 0≤8*x-D)
    unfold L
    grind
  have dn := Int.sq_nonneg D
  have a₁ : -(60*L)≤A ∧ A≤60*L := by unfold A; omega
  have a₂ : -(71*L*T)≤B ∧ B≤71*L*T := by
    have h₁:=Int.mul_nonneg (by omega : 0≤8*x+D) (by omega : 0≤x*T)
    have h₂:=Int.mul_nonneg (by omega : 0≤8*x-D) (by omega : 0≤x*T)
    have h₃:=Int.mul_nonneg (by omega : 0≤7*T-36) (by omega : 0≤L)
    unfold B L at *
    grind
  have ab:=intervalProduct A B (60*L) (71*L*T) a₁ a₂
  have low : 4*L*T^2≤W := by
    have h₁:=Int.mul_nonneg (by omega : 0≤8*x+D) (by omega : 0≤x*T)
    have h₂:=Int.mul_nonneg (by omega : 0≤T-16) (by omega : 0≤T+8)
    have h₃:=Int.mul_nonneg (by grind : 0≤4*T^2-32*T-76) (by omega : 0≤L)
    unfold W L at *
    grind
  have ap : A≠0 := by
    have h₁ : 12-6*x≠0 := by omega
    have h₂ : 12-2*x≠0 := by omega
    have h₃ : (12-6*x)*(12-2*x)≠0 := Int.mul_ne_zero h₁ h₂
    unfold A L
    grind
  have bp : B≠0 := by
    by_cases k : x≤2
    · have h₁:=Int.mul_nonneg (by omega : 0≤D-2*x) (by omega : 0≤x*T)
      have h₂:=Int.mul_pos (by omega : 0<16*T-28) lp
      unfold B L at *
      grind
    · by_cases eq : x=3
      · subst x; unfold B L; grind
      · have h₁:=Int.mul_nonneg (by omega : 0≤-x-D) (by omega : 0≤x*T)
        have h₂:=Int.mul_pos (by omega : 0<8*T-36) lp
        unfold B L at *
        grind
  have f₁ : x*T+D=12*(1+b*x) := by rw [hT,hD]; grind
  have f₂ : x*(T^3-3*T)+D=12*(1+c*x) := by rw [hC,hD]; grind
  have eq : V^2-W^2=A*B := by
    have h:=squareCompletion x D T
    rw [f₁,f₂] at h
    unfold V W A B L
    grind
  have ne : V≠W := by
    intro same
    rw [same, Int.sub_self] at eq
    exact Int.mul_ne_zero ap bp eq.symm
  have vp : 0≤V := by have h:=Int.mul_nonneg (by omega : 0≤x) hy; unfold V; grind
  have p := Int.mul_pos lt' tp
  have wp : 0<W := by grind
  have gap:=integerGap V W ne vp wp
  have endBound : (L*T)*T≤(L*T)*(1065*L) := by grind
  exact Int.le_of_mul_le_mul_left endBound lt'

#print axioms squareCompletion
#print axioms pellComparison
#print axioms firstBound
end W122.ChebyshevRunge
