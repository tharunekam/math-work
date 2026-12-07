import FieldPrimitiveReal

namespace Erdos132.FieldReparam

/-- Horner evaluation of a homogeneous binary form of total degree N.
With a list shorter than N+1 this retains the missing powers of the base. -/
def homogeneous (Z Q : ℝ) : Nat → List Int → ℝ
  | _, [] => 0
  | N, c::cs => (c:ℝ)*Q^N+Z*homogeneous Z Q (N-1) cs

theorem homogeneous_eval (Z Q : ℝ) (base : Q≠0) (cs : List Int) (N : Nat)
    (fits : cs.length≤N+1) :
    homogeneous Z Q N cs=Q^N*eval (Z/Q) cs := by
  induction cs generalizing N with
  | nil => simp [homogeneous,eval]
  | cons c cs ih =>
    cases N with
    | zero =>
      have empty : cs=[] := by
        have h : cs.length=0 := by simpa using fits
        exact List.length_eq_zero_iff.mp h
      subst cs
      simp [homogeneous,eval]
    | succ n =>
      have shorter : cs.length≤n+1 := by simpa using fits
      simp only [homogeneous,Nat.succ_sub_one,ih n shorter,eval,pow_succ]
      field_simp [base] <;> ring

theorem dehomogenize_factor (Z Q : ℝ) (base : Q≠0) {cs : List Int} {N : Nat}
    (fits : cs.length≤N+1) (vanishes : homogeneous Z Q N cs=0) :
    eval (Z/Q) cs=0 := by
  rw [homogeneous_eval Z Q base cs N fits] at vanishes
  exact (mul_eq_zero.mp vanishes).resolve_left (pow_ne_zero _ base)

theorem dehomogenize_coordinate {Z Q q : ℝ} (base : Q≠0) {L h : Int}
    {cs : List Int} {N : Nat} (fits : cs.length≤(N+1)+1)
    (coord : homogeneous ((L:ℝ)*Z) Q (N+1) cs=(h:ℝ)*q*Q^N) :
    eval ((L:ℝ)*(Z/Q)) cs*Q=(h:ℝ)*q := by
  rw [homogeneous_eval _ _ base _ _ fits,pow_succ] at coord
  have quotient : (L:ℝ)*Z/Q=(L:ℝ)*(Z/Q) := by ring
  rw [quotient] at coord
  apply (mul_left_cancel₀ (pow_ne_zero N base))
  calc
    Q^N*(eval ((L:ℝ)*(Z/Q)) cs*Q) =
        (Q^N*Q)*eval ((L:ℝ)*(Z/Q)) cs := by ring
    _ = (h:ℝ)*q*Q^N := coord
    _ = Q^N*((h:ℝ)*q) := by ring

end Erdos132.FieldReparam
#print axioms Erdos132.FieldReparam.homogeneous_eval
#print axioms Erdos132.FieldReparam.dehomogenize_factor
#print axioms Erdos132.FieldReparam.dehomogenize_coordinate
