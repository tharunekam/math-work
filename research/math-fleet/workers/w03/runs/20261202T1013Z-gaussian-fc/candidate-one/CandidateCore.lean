import Init

namespace PeggCandidate

/-- Gaussian integers represented by their real and imaginary coefficients. -/
structure Gaussian where
  re : Int
  im : Int
  deriving DecidableEq

def add (a b : Gaussian) : Gaussian := ⟨a.re+b.re, a.im+b.im⟩
def mul (a b : Gaussian) : Gaussian :=
  ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩
def one : Gaussian := ⟨1,0⟩
def pow (a : Gaussian) : Nat → Gaussian
  | 0 => one
  | n+1 => mul (pow a n) a
def norm (a : Gaussian) : Int := a.re*a.re+a.im*a.im

/-- The Bézout criterion for two Gaussian integers to be coprime. -/
def Coprime (a b : Gaussian) : Prop :=
  ∃ u v : Gaussian, add (mul u a) (mul v b) = one

def X : Gaussian := ⟨0,26823⟩
def Y : Gaussian := ⟨1451071247740792,-1451071247740792⟩
def Z : Gaussian := ⟨0,24216156455⟩

theorem coprimeXY : Coprime X Y :=
  ⟨⟨0,-379227135169927⟩,⟨-3505,-3505⟩,rfl⟩

theorem coprimeXZ : Coprime X Z :=
  ⟨⟨0,3874873933⟩,⟨0,-4292⟩,rfl⟩

theorem coprimeYZ : Coprime Y Z :=
  ⟨⟨7010633504,7010633504⟩,⟨0,840176988863337⟩,rfl⟩

theorem x_seventh : pow X 7 = ⟨0,-9989677021949269243835780321847⟩ := rfl
theorem y_square : pow Y 2 = ⟨0,-4211215532040037903928041574528⟩ := rfl
theorem z_cube : pow Z 3 = ⟨0,-14200892553989307147763821896375⟩ := rfl

theorem identity : add (pow X 7) (pow Y 2) = pow Z 3 := by
  rw [x_seventh,y_square,z_cube]
  rfl

/-- The complete arithmetic conditions for this specified primitive identity.
The integer exponent inequality is the cross-multiplied reciprocal-sum bound. -/
theorem primitive_identity :
    add (pow X 7) (pow Y 2) = pow Z 3 ∧
    Coprime X Y ∧ Coprime X Z ∧ Coprime Y Z ∧
    1 < norm X ∧ 1 < norm Y ∧ 1 < norm Z ∧
    (7*2 + 7*3 + 2*3 : Nat) < 7*2*3 :=
  ⟨identity,coprimeXY,coprimeXZ,coprimeYZ,by decide,by decide,by decide,by decide⟩

#print axioms primitive_identity
end PeggCandidate
