import BinaryFreyFields
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace BealFiveThree
namespace FreyAtTwo

/-- The two affine equations in Jaswal, Lemma 2.22(a); true denotes even Y. -/
def affine {K : Type*} [Field K] : Bool → K × K → Prop
  | true, (u,w) => w^2 + (u^3+1)*w = 1
  | false, (u,w) => w^2 + u^3*w = u

instance {K : Type*} [Field K] [DecidableEq K] (b : Bool) (x : K×K) :
    Decidable (affine b x) := by
  obtain ⟨u,w⟩ := x
  cases b <;> unfold affine <;> infer_instance

/-- In the infinity chart v=w/u³, both characteristic-two equations have v²+v=0. -/
abbrev Points (K : Type*) [Field K] (b : Bool) :=
  {x : K × K // affine b x} ⊕ {v : K // v^2+v=0}

private theorem map_affine {K L : Type*} [Field K] [Field L] (f : K ≃+* L)
    {b : Bool} {u w : K} (h : affine b (u,w)) : affine b (f u, f w) := by
  cases b <;> unfold affine at h ⊢ <;> simpa only [map_pow, map_add, map_mul, map_zero, map_one] using congrArg f h

private def moveAffine {K L : Type*} [Field K] [Field L] (f : K ≃+* L) (b : Bool) :
    {x : K × K // affine b x} → {x : L × L // affine b x} :=
  fun x => ⟨(f x.val.1, f x.val.2), map_affine f x.property⟩

private def moveInfinity {K L : Type*} [Field K] [Field L] (f : K ≃+* L) :
    {v : K // v^2+v=0} → {v : L // v^2+v=0} :=
  fun v => ⟨f v.val, by simpa only [map_add,map_pow,map_zero] using congrArg f v.property⟩

def pointEquiv {K L : Type*} [Field K] [Field L] (f : K ≃+* L) (b : Bool) :
    Points K b ≃ Points L b := by
  refine Equiv.sumCongr ⟨moveAffine f b,moveAffine f.symm b,?_,?_⟩
    ⟨moveInfinity f,moveInfinity f.symm,?_,?_⟩
  · intro x; apply Subtype.ext; exact Prod.ext (f.symm_apply_apply _) (f.symm_apply_apply _)
  · intro x; apply Subtype.ext; exact Prod.ext (f.apply_symm_apply _) (f.apply_symm_apply _)
  · intro x; apply Subtype.ext; exact f.symm_apply_apply _
  · intro x; apply Subtype.ext; exact f.apply_symm_apply _

theorem canonical_four : Fintype.card (Points BinaryFour true) = 7 ∧
    Fintype.card (Points BinaryFour false) = 5 := by decide +kernel

theorem canonical_sixteen : Fintype.card (Points BinarySixteen true) = 31 ∧
    Fintype.card (Points BinarySixteen false) = 33 := by decide +kernel

theorem count_over_four (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (size : Fintype.card K=4) :
    Fintype.card (Points K true)=7 ∧ Fintype.card (Points K false)=5 := by
  let f : K ≃+* BinaryFour := FiniteField.ringEquivOfCardEq (size.trans BinaryFour.cardinality.symm)
  exact ⟨(Fintype.card_congr (pointEquiv f true)).trans canonical_four.1,
         (Fintype.card_congr (pointEquiv f false)).trans canonical_four.2⟩

theorem count_over_sixteen (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (size : Fintype.card K=16) :
    Fintype.card (Points K true)=31 ∧ Fintype.card (Points K false)=33 := by
  let f : K ≃+* BinarySixteen := FiniteField.ringEquivOfCardEq (size.trans BinarySixteen.cardinality.symm)
  exact ⟨(Fintype.card_congr (pointEquiv f true)).trans canonical_sixteen.1,
         (Fintype.card_congr (pointEquiv f false)).trans canonical_sixteen.2⟩

/-- The first two trace identities determine the coefficients in the even-Y branch. -/
theorem even_Y_coefficients {s c : ℤ} (first : 5-s=7) (second : 17-(s^2-2*c)=31) :
    s = -2 ∧ c = 9 ∧ ∀ x : ℤ, x^4 - s*x^3 + c*x^2 - 4*s*x + 16 = (x^2+x+4)^2 := by
  obtain rfl : s = -2 := by omega
  obtain rfl : c = 9 := by norm_num at second; omega
  exact ⟨rfl,rfl,fun x => by ring⟩

/-- The first two trace identities determine the coefficients in the even-X branch. -/
theorem even_X_coefficients {s c : ℤ} (first : 5-s=5) (second : 17-(s^2-2*c)=33) :
    s = 0 ∧ c = 8 ∧ ∀ x : ℤ, x^4 - s*x^3 + c*x^2 - 4*s*x + 16 = (x^2+4)^2 := by
  obtain rfl : s = 0 := by omega
  obtain rfl : c = 8 := by norm_num at second; omega
  exact ⟨rfl,rfl,fun x => by ring⟩

#print axioms canonical_four
#print axioms canonical_sixteen
#print axioms count_over_four
#print axioms count_over_sixteen
#print axioms even_Y_coefficients
#print axioms even_X_coefficients
end FreyAtTwo
end BealFiveThree
