import Std

namespace W163.DependentCosets

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def q (i : Fin 10) : Nat := #[0,3,10,11,12,15,19,21,27,30][i.val]!

def tri (a b c : Bool) : Bool := (a ^^ b) ^^ c

def planeLabel (a b : Nat) : Bool :=
  let c := Nat.xor a b
  let lo := min a (min b c)
  let hi := max a (max b c)
  ([(5, 29), (5, 30), (6, 14), (6, 13), (6, 22), (6, 21), (8, 29), (8, 30), (9, 29), (9, 31), (10, 30), (10, 31), (11, 26), (11, 25), (11, 31), (11, 30), (11, 29), (12, 29), (12, 30), (12, 25), (12, 26), (13, 29), (13, 30), (14, 30), (14, 31), (14, 26), (14, 25), (15, 30), (15, 29), (15, 26), (15, 25)] : List (Nat × Nat)).contains (lo, hi)

def color (i j k : Fin 10) : Bool :=
  planeLabel (Nat.xor (q i) (q j)) (Nat.xor (q i) (q k))

theorem compatible : ∀ i j k l : Fin 10,
    (tri (color i j k) (color i j l) (color i k l) ^^ color j k l) = false := by
  decide

theorem relation_impossible (a b c d e f : Bool) :
    false = tri a b c → false = tri a d e →
    false = tri f d b → true = tri f c e → False := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem not_direction_coboundary (f : Nat → Bool)
    (h : ∀ i j k : Fin 10, color i j k =
      tri (f (Nat.xor (q i) (q j))) (f (Nat.xor (q i) (q k)))
          (f (Nat.xor (q j) (q k)))) : False := by
  have h1 := h 2 3 9
  have h2 := h 2 3 6
  have h3 := h 1 5 8
  have h4 := h 0 4 7
  change false = tri (f 1) (f 20) (f 21) at h1
  change false = tri (f 1) (f 25) (f 24) at h2
  change false = tri (f 12) (f 24) (f 20) at h3
  change true = tri (f 12) (f 21) (f 25) at h4
  have hs : ∀ x y z : Bool, tri x y z = tri x z y := by
    intro x y z
    cases x <;> cases y <;> cases z <;> decide
  rw [hs (f 1) (f 25) (f 24)] at h2
  exact relation_impossible (f 1) (f 20) (f 21) (f 24) (f 25) (f 12) h1 h2 h3 h4

#print axioms compatible
#print axioms relation_impossible
#print axioms not_direction_coboundary

theorem mixedForced (t a b u : Bool) :
    (tri t a b ^^ u) = false → u = tri t a b := by
  cases t <;> cases a <;> cases b <;> cases u <;> decide

theorem mixedWithRepeat (g l : Bool) :
    tri false g (g ^^ l) = l := by
  cases g <;> cases l <;> decide

theorem mixedFromPrimitive (gxy gxz gyz a b : Bool) :
    tri (gxy ^^ a) (gxz ^^ b) gyz = tri (tri gxy gxz gyz) a b := by
  cases gxy <;> cases gxz <;> cases gyz <;> cases a <;> cases b <;> decide

theorem rectangleDescend (p00 p10 p01 p11 g : Bool) :
    (p00 ^^ p10) = g → (p00 ^^ p01) = g → (p10 ^^ p11) = g →
    p00 = p11 ∧ p10 = p01 := by
  cases p00 <;> cases p10 <;> cases p01 <;> cases p11 <;> cases g <;> decide

theorem tetraFromPrimitive (a b c d e f : Bool) :
    (tri (tri a b d) (tri a c e) (tri b c f) ^^ tri d e f) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

#print axioms mixedForced
#print axioms mixedWithRepeat
#print axioms mixedFromPrimitive
#print axioms rectangleDescend
#print axioms tetraFromPrimitive
end W163.DependentCosets
