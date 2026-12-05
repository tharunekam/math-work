import Std

/-! Quadratic rational algebra with a fixed nonsquare radicand. -/
namespace Ramsey552.QuadraticRat
open Lean.Grind
set_option linter.unusedSimpArgs false
structure Q (D : Rat) where
  re : Rat
  im : Rat
  deriving DecidableEq

variable {D : Rat}
private theorem ext {x y : Q D} (a : x.re=y.re) (b : x.im=y.im) : x=y := by
  cases x; cases y; grind

def val (r : Rat) : Q D := ⟨r,0⟩
def ad (x y : Q D) : Q D := ⟨x.re+y.re,x.im+y.im⟩
def ml (x y : Q D) : Q D := ⟨x.re*y.re+D*x.im*y.im,x.re*y.im+x.im*y.re⟩
def ng (x : Q D) : Q D := ⟨-x.re,-x.im⟩

instance : Add (Q D) := ⟨ad⟩
instance : Mul (Q D) := ⟨ml⟩
instance : Neg (Q D) := ⟨ng⟩
instance : Sub (Q D) := ⟨fun x y=>ad x (ng y)⟩
instance : NatCast (Q D) := ⟨fun n=>val n⟩
instance (n : Nat) : OfNat (Q D) n := ⟨val n⟩
instance : IntCast (Q D) := ⟨fun z=>val z⟩
instance : SMul Nat (Q D) := ⟨fun n a=>ml (val n) a⟩
instance : SMul Int (Q D) := ⟨fun n a=>ml (val n) a⟩
private def pw (x : Q D) : Nat→Q D
  | 0=>1
  | n+1=>pw x n*x
instance : HPow (Q D) Nat (Q D) := ⟨pw⟩

private theorem add_re (x y : Q D) : (x+y).re=x.re+y.re := rfl
private theorem add_im (x y : Q D) : (x+y).im=x.im+y.im := rfl
private theorem mul_re (x y : Q D) : (x*y).re=x.re*y.re+D*x.im*y.im := rfl
private theorem mul_im (x y : Q D) : (x*y).im=x.re*y.im+x.im*y.re := rfl
private theorem neg_re (x : Q D) : (-x).re= -x.re := rfl
private theorem neg_im (x : Q D) : (-x).im= -x.im := rfl
private theorem num_re (n : Nat) : (OfNat.ofNat n : Q D).re=(n:Rat) := rfl
private theorem num_im (n : Nat) : (OfNat.ofNat n : Q D).im=0 := rfl

private theorem zerore : (0 : Q D).re=0 := rfl
private theorem zeroim : (0 : Q D).im=0 := rfl
private theorem onere : (1 : Q D).re=1 := rfl
private theorem oneim : (1 : Q D).im=0 := rfl

macro "coords" : tactic => `(tactic| (apply ext <;>
  simp only [add_re,add_im,mul_re,mul_im,neg_re,neg_im,num_re,num_im,zerore,zeroim,onere,oneim] <;> grind +ring))

instance : CommRing (Q D) where
  add_zero _ := by coords
  add_comm _ _ := by coords
  add_assoc _ _ _ := by coords
  mul_assoc _ _ _ := by coords
  mul_one _ := by coords
  one_mul _ := by coords
  left_distrib _ _ _ := by coords
  right_distrib _ _ _ := by coords
  zero_mul _ := by coords
  mul_zero _ := by coords
  mul_comm _ _ := by coords
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by apply ext <;> simp only [num_re,num_im,onere,oneim,add_re,add_im] <;> grind +ring
  neg_add_cancel _ := by coords
  sub_eq_add_neg _ _ := rfl
  neg_zsmul z a := by
    change val (-z : Int)*a= -(val (z:Int)*a)
    apply ext <;> simp only [mul_re,mul_im,neg_re,neg_im,val] <;> grind +ring
  zsmul_natCast_eq_nsmul := by intros;rfl
  intCast_ofNat := by intros;rfl
  intCast_neg z := by
    change val (-z:Int)= -val (z:Int)
    apply ext <;> simp only [val,neg_re,neg_im] <;> grind +ring

theorem unit (ns : ¬∃r:Rat,r*r=D) (x : Q D) (nz : x≠0) : ∃y,x*y=1 := by
  let a:=x.re
  let b:=x.im
  let norm:=a*a-D*b*b
  have norm_ne : norm≠0 := by
    intro bad
    by_cases zero:b=0
    · have aa : a*a=0 := by dsimp [norm] at bad;grind +ring
      have az : a=0 := by grind
      exact nz (ext az zero)
    · have bi:=Rat.mul_inv_cancel b zero
      apply ns
      refine ⟨a*b⁻¹,?_⟩
      dsimp [norm] at bad
      grind +ring
  have inv:=Rat.mul_inv_cancel norm norm_ne
  refine ⟨⟨a*norm⁻¹,-b*norm⁻¹⟩,?_⟩
  apply ext <;> simp only [mul_re,mul_im,num_re,num_im,zerore,zeroim,onere,oneim]
  · change a*(a*norm⁻¹)+D*b*(-b*norm⁻¹)=1
    calc
      _ = norm*norm⁻¹ := by dsimp [norm];grind +ring
      _ = _ := inv
  · change a*(-b*norm⁻¹)+b*(a*norm⁻¹)=0
    grind +ring

theorem val_zero : val 0=(0:Q D) := rfl
theorem val_add (a b : Rat) : val (a+b)=(val a:Q D)+val b := by
  apply ext <;> simp only [add_re,add_im,val] <;> grind +ring
theorem val_mul (a b : Rat) : val (a*b)=(val a:Q D)*val b := by
  apply ext <;> simp only [mul_re,mul_im,val] <;> grind +ring

def root (D : Rat) : Q D := ⟨0,1⟩
theorem root_sq (D : Rat) : root D*root D=val D := by
  apply ext <;> simp only [mul_re,mul_im,val,root] <;> grind +ring
theorem real_root_diff (a b : Nat) :
    (root D*((OfNat.ofNat a : Q D)-OfNat.ofNat b)).re=0 := by
  change 0*((a:Rat) + -(b:Rat))+D*1*(0+ -0)=0
  grind +ring

#print axioms unit
end Ramsey552.QuadraticRat
