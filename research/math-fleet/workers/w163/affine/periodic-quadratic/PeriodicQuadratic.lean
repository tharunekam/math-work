import Mathlib

namespace W163.PeriodicQuadratic

abbrev Bits3 := Bool × Bool × Bool

def wedge3 (a b : Bits3) : Bits3 :=
  (Bool.xor (a.1 && b.2.1) (a.2.1 && b.1),
   Bool.xor (a.1 && b.2.2) (a.2.2 && b.1),
   Bool.xor (a.2.1 && b.2.2) (a.2.2 && b.2.1))

def polar3 (u v w : Bool) (p q : Bits3) : Bool :=
  Bool.xor (u && Bool.xor (p.1 && q.2.1) (p.2.1 && q.1))
    (Bool.xor (v && Bool.xor (p.1 && q.2.2) (p.2.2 && q.1))
              (w && Bool.xor (p.2.1 && q.2.2) (p.2.2 && q.2.1)))

def tet3 (u v w : Bool) (a b c : Bits3) : Bool :=
  let p := wedge3 a b
  let q := wedge3 a c
  let r := wedge3 b c
  Bool.xor (polar3 u v w p q)
    (Bool.xor (polar3 u v w p r) (polar3 u v w q r))

-- Three explicitly chosen anchored tetrahedra among the six points
-- 0,d,a,d+a,b,d+b force the whole three-dimensional polar form to zero.
theorem threeParallelPairsForcePolarZero (u v w : Bool)
    (h1 : tet3 u v w (true,true,false) (false,false,true) (true,false,true) = false)
    (h2 : tet3 u v w (false,true,false) (false,false,true) (true,false,true) = false)
    (h3 : tet3 u v w (false,true,false) (true,true,false) (true,false,true) = false) :
    u = false ∧ v = false ∧ w = false := by
  revert h1 h2 h3
  cases u <;> cases v <;> cases w <;> decide

theorem crossMatches (a b c : Bool) (h1 : Bool.xor a b = false)
    (h2 : Bool.xor a c = false) : a = b ∧ a = c := by
  revert h1 h2
  cases a <;> cases b <;> cases c <;> decide

theorem fourFormGaugeCancellation (a b c f : Bool) :
    Bool.xor (Bool.xor a f) (Bool.xor b f) = Bool.xor a b ∧
    Bool.xor (Bool.xor a f) (Bool.xor c f) = Bool.xor a c := by
  cases a <;> cases b <;> cases c <;> cases f <;> decide

theorem radicalAdd {A : Type} (add : A → A → A)
    (K : A → A → A → A → Bool)
    (hadd : ∀ a b x y z, K (add a b) x y z = Bool.xor (K a x y z) (K b x y z))
    (a b : A) (ha : ∀ x y z, K a x y z = false)
    (hb : ∀ x y z, K b x y z = false) :
    ∀ x y z, K (add a b) x y z = false := by
  intro x y z
  rw [hadd, ha x y z, hb x y z] <;> rfl

theorem repeatedProjectionParity (a b : Bool) :
    Bool.xor a (Bool.xor b (Bool.xor a b)) = false := by
  cases a <;> cases b <;> decide

#print axioms threeParallelPairsForcePolarZero
#print axioms crossMatches
#print axioms fourFormGaugeCancellation
#print axioms radicalAdd
#print axioms repeatedProjectionParity

end W163.PeriodicQuadratic
