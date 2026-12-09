module
prelude
public import Init.Grind
public import Init.Data.Int.OfNat
public import Init.GrindInstances.Ring.Nat
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.TripleResidueCapacity

/-- Ordered draws from the three residue classes with zero sum modulo three. -/
def zeroMass (a b c : Nat) := a^3 + b^3 + c^3 + 6*a*b*c

/-- Ordered draws with nonzero sum modulo three have two equal residues. -/
def unitMass (a b c : Nat) :=
  3*(a^2*(b+c)+b^2*(a+c)+c^2*(a+b))

private theorem ordered (a b c : Nat) (hc : c ≤ b) (hb : b ≤ a) :
    (a+b+c)^3 ≤ 4*zeroMass a b c := by
  let u := a-b
  let v := b-c
  have aForm : a=c+v+u := by dsimp [u,v]; omega
  have bForm : b=c+v := by dsimp [v]; omega
  have identity (z v u : Nat) :
      4*zeroMass (z+v+u) (z+v) z =
      ((z+v+u)+(z+v)+z)^3 + 3*(2*v+u)*u^2 +
      3*z*(2*v+u)^2 + 9*z^2*(2*v+u) + 9*z^3 := by
    unfold zeroMass
    grind only
  have eq := identity c v u
  rw [aForm,bForm]
  omega

/-- At least one fourth of all ordered triples have zero residue. -/
theorem zero_lower (a b c : Nat) : (a+b+c)^3 ≤ 4*zeroMass a b c := by
  have cases' : (c≤b ∧ b≤a) ∨ (b≤c ∧ c≤a) ∨ (c≤a ∧ a≤b) ∨
      (a≤c ∧ c≤b) ∨ (b≤a ∧ a≤c) ∨ (a≤b ∧ b≤c) := by omega
  rcases cases' with h|h|h|h|h|h
  · exact ordered a b c h.1 h.2
  · have q := ordered a c b h.1 h.2
    simpa only [zeroMass,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q
  · have q := ordered b a c h.1 h.2
    simpa only [zeroMass,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q
  · have q := ordered b c a h.1 h.2
    simpa only [zeroMass,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q
  · have q := ordered c a b h.1 h.2
    simpa only [zeroMass,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q
  · have q := ordered c b a h.1 h.2
    simpa only [zeroMass,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q

/-- The sharp unit-residue upper fraction is three quarters. -/
theorem unit_upper (a b c : Nat) : 4*unitMass a b c ≤ 3*(a+b+c)^3 := by
  have partition : zeroMass a b c + unitMass a b c = (a+b+c)^3 := by
    unfold zeroMass unitMass
    grind only
  have lower := zero_lower a b c
  omega

theorem attained (n : Nat) : 4*unitMass n n 0 = 3*(n+n+0)^3 := by
  unfold unitMass
  grind only

end Erdos41.TripleResidueCapacity
#print axioms Erdos41.TripleResidueCapacity.zero_lower
#print axioms Erdos41.TripleResidueCapacity.unit_upper
#print axioms Erdos41.TripleResidueCapacity.attained
