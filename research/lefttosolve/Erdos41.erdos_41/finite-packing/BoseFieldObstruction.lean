module
prelude
public import BoseFieldMinors
public import BoseFourPointUniversalRoot

@[expose] public section
namespace Erdos41.BoseDegreeThree
open Lean.Grind
open BoseFourPointIdentity BosePolynomialEvaluation
attribute [local instance] Ring.intCast Semiring.natCast
universe u
variable {K : Type u} [Field K]

private theorem factor_ne (s : K) (sn : s≠0) (dn : den s≠0) (n : Nat) :
    atPoint s (factor n)≠0 := by
  have df : den s=(1+s)*(1+s^2) := by unfold den; grind
  have n1 : 1+s≠0 := by intro h; exact dn (by rw [df,h,Semiring.zero_mul])
  have n2 : 1+s^2≠0 := by intro h; exact dn (by rw [df,h,Semiring.mul_zero])
  have hS : atPoint s [0,1]=s := by simp only [atPoint,Ring.intCast_zero,Ring.intCast_one]; grind
  have h1 : atPoint s [1,1]=1+s := by simp only [atPoint,Ring.intCast_one]; grind
  have h2 : atPoint s [1,0,1]=1+s^2 := by simp only [atPoint,Ring.intCast_zero,Ring.intCast_one]; grind
  intro eq
  simp only [factor,at_mul,at_power,hS,h1,h2] at eq
  rcases Field.of_mul_eq_zero eq with he|he
  · exact sn (Field.of_pow_eq_zero s n he)
  · rcases Field.of_mul_eq_zero he with he|he
    · exact n1 (Field.of_pow_eq_zero (1+s) 7 he)
    · exact n2 (Field.of_pow_eq_zero (1+s^2) 7 he)

private theorem normalized_zero (s : K) {p f : Poly} {n : Nat} (sn : s≠0) (dn : den s≠0)
    (ident : normalize p=normalize (mul (factor n) f)) (hz : atPoint s p=0) :
    atPoint s f=0 := by
  have rel:=congrArg (atPoint s) ident
  rw [at_normalize,at_normalize,at_mul,hz] at rel
  exact (Field.of_mul_eq_zero rel.symm).resolve_left (factor_ne s sn dn n)

private theorem selected_root (s : K) (h0 : atPoint s F0=0)
    (h1 : atPoint s F1=0) (h2 : atPoint s F2=0) :
    let r:=atPoint s BoseFourPointUniversalRoot.root
    den s*r^3+(s+s^2+s^3)*r^2+(s^2+s^3)*r+s^3=0 := by
  have rel:=congrArg (atPoint s) BoseFourPointUniversalRoot.root_identity
  simp only [at_normalize,BoseFourPointUniversalRoot.cubicValue,at_add,at_mul,at_power,
    h0,h1,h2,Semiring.mul_zero,Semiring.add_zero] at rel
  have hd : atPoint s D=den s ∧ atPoint s c0=s^3 ∧ atPoint s c1=s^2+s^3 ∧
      atPoint s c2=s+s^2+s^3 := by
    simp only [D,c0,c1,c2,den,atPoint,Ring.intCast_zero,Ring.intCast_one]
    grind
  rw [hd.1,hd.2.1,hd.2.2.1,hd.2.2.2] at rel
  dsimp only
  grind

theorem no_base_root (B : Base K) (t r a b c : K) (ind : Independent B t)
    (hr : B.Mem r) (ha : B.Mem a) (hb : B.Mem b)
    (h : t^3+a*t^2+b*t+c=0) (g : r^3+a*r^2+b*r+c=0) : False := by
  have eq : (t-r)*(t^2+(a+r)*t+(b+a*r+r^2))=0 := by
    calc (t-r)*(t^2+(a+r)*t+(b+a*r+r^2)) =
        (t^3+a*t^2+b*t+c)-(r^3+a*r^2+b*r+c) := by grind
         _ = 0 := by rw [h,g]; grind
  rcases Field.of_mul_eq_zero eq with e|e
  · have z : (-r)+1*t+0*t^2=0 := by grind
    exact Field.zero_ne_one (ind _ _ _ (B.neg hr) B.one B.zero z).2.1.symm
  · have z : (b+a*r+r^2)+(a+r)*t+1*t^2=0 := by grind
    exact Field.zero_ne_one
      (ind _ _ _ (B.add (B.add hb (B.mul ha hr)) (B.pow hr 2)) (B.add ha hr) B.one z).2.2.symm

theorem no_four_collinear_powers (B : Base K) (t a b c u v : K)
    (ha : B.Mem a) (hb : B.Mem b) (hc : B.Mem c) (hu : B.Mem u) (hv : B.Mem v)
    (ind : Independent B t) (different : t^4≠1)
    (cubic : t^3+a*t^2+b*t+c=0)
    (first : t^5-1=u*(t^4-1)) (second : t^23-1=v*(t^4-1)) : False := by
  obtain ⟨s,hs,sn,dn,ea,eb,ec⟩:=quartic_parameters B t a b c u ha hb hc hu ind different cubic first
  have scaled:=cubic_scaled s t a b c ea eb ec cubic
  obtain ⟨m0,m1,m2⟩:=vanishing_minors B s t v hs hv ind dn scaled second
  have z0:=normalized_zero s sn dn minor0 m0
  have z1:=normalized_zero s sn dn minor1 m1
  have z2:=normalized_zero s sn dn minor2 m2
  let r:=atPoint s BoseFourPointUniversalRoot.root
  have zero : den s*r^3+(s+s^2+s^3)*r^2+(s^2+s^3)*r+s^3=0 := selected_root s z0 z1 z2
  rw [←ea,←eb,←ec] at zero
  have eq : den s*(r^3+a*r^2+b*r+c)=0 := by grind
  exact no_base_root B t r a b c ind (B.value hs _) ha hb cubic
    ((Field.of_mul_eq_zero eq).resolve_left dn)

end Erdos41.BoseDegreeThree
#print axioms Erdos41.BoseDegreeThree.no_four_collinear_powers
