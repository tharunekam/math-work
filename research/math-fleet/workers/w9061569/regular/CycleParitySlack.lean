import Mathlib

namespace Erdos552

/-- A connected paired component pays a template slack proportional to its odd boundary. -/
theorem cycle_parity_slack_component (g f p b r D : ℕ)
    (hg : 4 ≤ g) (hr : g ≤ r)
    (hledger : 3*f=2*p+b) (hconn : f ≤ p+1)
    (hbound : r ≤ b) (hslack : 2*f=b+D) :
    r ≤ D+4 ∧ g*r ≤ g*D+4*r := by
  have h : r ≤ D+4 := by omega
  constructor
  · exact h
  · have h1 := Nat.mul_le_mul_left g h
    rw [Nat.mul_add] at h1
    omega

/-- Girth-scaled component debits transfer to the total budget. -/
theorem cycle_parity_global (g R r F f O p D s : ℕ)
    (hg : 4 ≤ g) (hR : R ≤ r) (hF : f ≤ F) (hO : 2*p ≤ O) (hD : s ≤ D)
    (hf : g*r ≤ g*f+2*r) (hp : g*r ≤ g*p+3*r)
    (hs : g*r ≤ g*s+4*r) :
    g*R ≤ g*F+2*R ∧ 2*g*R ≤ g*O+6*R ∧ g*R ≤ g*D+4*R := by
  have h1 : g*R ≤ g*r := Nat.mul_le_mul_left g hR
  have h2 : g*f ≤ g*F := Nat.mul_le_mul_left g hF
  have h3 : g*(2*p) ≤ g*O := Nat.mul_le_mul_left g hO
  have h4 : g*s ≤ g*D := Nat.mul_le_mul_left g hD
  have h5 : (g-2)*R ≤ (g-2)*r := Nat.mul_le_mul_left (g-2) hR
  have h6 : (g-3)*R ≤ (g-3)*r := Nat.mul_le_mul_left (g-3) hR
  have h7 : (g-4)*R ≤ (g-4)*r := Nat.mul_le_mul_left (g-4) hR
  have he2 : g-2+2=g := by omega
  have he3 : g-3+3=g := by omega
  have he4 : g-4+4=g := by omega
  have eq2R : (g-2)*R+2*R=g*R := by rw [← Nat.add_mul,he2]
  have eq2r : (g-2)*r+2*r=g*r := by rw [← Nat.add_mul,he2]
  have eq3R : (g-3)*R+3*R=g*R := by rw [← Nat.add_mul,he3]
  have eq3r : (g-3)*r+3*r=g*r := by rw [← Nat.add_mul,he3]
  have eq4R : (g-4)*R+4*R=g*R := by rw [← Nat.add_mul,he4]
  have eq4r : (g-4)*r+4*r=g*r := by rw [← Nat.add_mul,he4]
  have ho : g*(2*p)=2*(g*p) := by ring
  rw [ho] at h3
  constructor
  · omega
  constructor
  · rw [Nat.mul_assoc 2 g R]
    omega
  · omega

/-- The exact fractional cycle allocation is incompatible with the integral slack debit. -/
theorem cycle_fractional_slack_separation (k T D : ℕ)
    (hk : 9 ≤ k) (hT : 3*T=8*k) (hD : 2*T=5*k+D)
    (hrequired : k ≤ D+4) : False := by omega

/-- Combining the distinct-class and repeated-class integer packets. -/
theorem cycle_combined_residue_debit (g R X F A : ℕ)
    (hf : g*R ≤ g*F+2*R) (hX : 3*F+2*A ≤ X) :
    3*g*R+2*g*A ≤ g*X+6*R := by
  have h := Nat.mul_le_mul_left g hX
  rw [Nat.mul_add] at h
  have h1 : g*(3*F)=3*(g*F) := by ring
  have h2 : g*(2*A)=2*(g*A) := by ring
  rw [h1,h2] at h
  rw [Nat.mul_assoc 3 g R, Nat.mul_assoc 2 g A]
  omega

end Erdos552

#print axioms Erdos552.cycle_parity_slack_component
#print axioms Erdos552.cycle_parity_global
#print axioms Erdos552.cycle_fractional_slack_separation
#print axioms Erdos552.cycle_combined_residue_debit
