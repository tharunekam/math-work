import Lean

namespace W163.BilinearProduct

-- Abstract additive generation.  The finite-field dimension count is analytic.
inductive Generated {V : Type} (zero : V) (add : V → V → V)
    (B : V → Prop) : V → Prop where
  | origin : Generated zero add B zero
  | generator {x : V} : B x → Generated zero add B x
  | sum {x y : V} : Generated zero add B x →
      Generated zero add B y → Generated zero add B (add x y)

theorem kernelOnGenerated {V Q : Type} (zero : V) (add : V → V → V)
    (B : V → Prop) (phi : V → Q → Bool) (z : Q)
    (hz : phi zero z = false)
    (ha : ∀ x y, phi (add x y) z = Bool.xor (phi x z) (phi y z))
    (hb : ∀ x, B x → phi x z = false)
    {v : V} (hv : Generated zero add B v) : phi v z = false := by
  induction hv with
  | origin => exact hz
  | generator h => exact hb _ h
  | sum hx hy ihx ihy => simp [ha, ihx, ihy]

theorem arbitrarySlice {I : Type} (F : (I → Bool) → Bool)
    (f : I → Bool) (h : ∀ i, f i = false) :
    F f = F (fun _ => false) := by
  have he : f = (fun _ => false) := funext h
  rw [he]

def masked (same bit : Bool) : Bool := if same then bit else false

def tripleBit (p q r a b c : Bool) : Bool :=
  if p && q && r then Bool.xor (Bool.xor a b) c
  else if p then a else if q then b else if r then c else false

-- Quotient equalities admit only 000, 100, 010, 001 and 111.
theorem triplePotential (p q r a b c : Bool) :
    ((p && q) = true → r = true) →
    ((p && r) = true → q = true) →
    ((q && r) = true → p = true) →
    tripleBit p q r a b c =
      Bool.xor (Bool.xor (masked p a) (masked q b)) (masked r c) := by
  cases p <;> cases q <;> cases r <;> cases a <;> cases b <;> cases c <;> decide

def tri (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c

theorem tetrahedronCancellation (a b c d e f : Bool) :
    Bool.xor (Bool.xor (tri a b d) (tri a c e))
      (Bool.xor (tri b c f) (tri d e f)) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem compatibleFromEdgePotential {X : Type} (edge : X → X → Bool)
    (t : X → X → X → Bool)
    (h : ∀ x y z, t x y z = tri (edge x y) (edge x z) (edge y z))
    (a b c d : X) :
    Bool.xor (Bool.xor (t a b c) (t a b d))
      (Bool.xor (t a c d) (t b c d)) = false := by
  rw [h a b c, h a b d, h a c d, h b c d]
  exact tetrahedronCancellation (edge a b) (edge a c) (edge a d)
    (edge b c) (edge b d) (edge c d)

#print axioms kernelOnGenerated
#print axioms arbitrarySlice
#print axioms triplePotential
#print axioms tetrahedronCancellation
#print axioms compatibleFromEdgePotential
end W163.BilinearProduct
