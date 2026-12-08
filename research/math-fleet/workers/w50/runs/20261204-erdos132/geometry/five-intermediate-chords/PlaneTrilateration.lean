prelude
import Init.Grind
import Init.Tactics

namespace Erdos132.PlaneTrilateration

open Lean.Grind
variable {K : Type} [Field K]

def squared (k : K) (p q : K × K) : K :=
  (p.1-q.1)^2 + k*(p.2-q.2)^2

def det (a b c : K × K) : K :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

private theorem same_linear {k : K} {p q a b : K × K} (two : (2:K) ≠ 0)
    (ha : squared k p a = squared k q a) (hb : squared k p b = squared k q b) :
    (p.1-q.1)*(b.1-a.1) + k*(p.2-q.2)*(b.2-a.2) = 0 := by
  unfold squared at ha hb
  have h : (2:K)*((p.1-q.1)*(b.1-a.1)+k*(p.2-q.2)*(b.2-a.2))=0 := by grind
  exact (Field.of_mul_eq_zero h).resolve_left two

/-- Agreement of three squared spokes at noncollinear reference points
determines a site over any field of characteristic different from two. -/
theorem three_spokes {k : K} {p q a b c : K × K}
    (two : (2:K) ≠ 0) (weight : k ≠ 0) (frame : det a b c ≠ 0)
    (ha : squared k p a = squared k q a) (hb : squared k p b = squared k q b)
    (hc : squared k p c = squared k q c) : p = q := by
  have u := same_linear two ha hb
  have v := same_linear two ha hc
  have e1 := congrArg (fun z : K => z*(c.2-a.2)) u
  have e2 := congrArg (fun z : K => z*(b.2-a.2)) v
  have e3 := congrArg (fun z : K => z*(b.1-a.1)) v
  have e4 := congrArg (fun z : K => z*(c.1-a.1)) u
  have x : (p.1-q.1)*det a b c = 0 := by unfold det; grind
  have y : k*((p.2-q.2)*det a b c) = 0 := by unfold det; grind
  have px := (Field.of_mul_eq_zero x).resolve_right frame
  have py := (Field.of_mul_eq_zero ((Field.of_mul_eq_zero y).resolve_left weight)).resolve_right frame
  apply Prod.ext
  · grind
  · grind

/-- For equal-radius pins the two subtracted spoke equations have no
constant term. These are the Cramer rows used by the enumeration. -/
theorem spoke_difference (k : K) (p a b : K × K)
    (circle : a.1^2+k*a.2^2=b.1^2+k*b.2^2) :
    squared k p a - squared k p b = 2*p.1*(b.1-a.1) + 2*k*p.2*(b.2-a.2) := by
  unfold squared
  grind

/-- The exact determinant-scaled coordinates avoid division in the
reconstruction over polynomial and residue presentations. -/
theorem cramer_coordinates (k : K) (p a b c : K × K)
    (ab : a.1^2+k*a.2^2=b.1^2+k*b.2^2)
    (ac : a.1^2+k*a.2^2=c.1^2+k*c.2^2) :
    let u := squared k p a - squared k p b
    let v := squared k p a - squared k p c
    (4*k*det a b c)*p.1 = u*(2*k*(c.2-a.2))-v*(2*k*(b.2-a.2)) ∧
    (4*k*det a b c)*p.2 = v*(2*(b.1-a.1))-u*(2*(c.1-a.1)) := by
  dsimp only
  rw [spoke_difference k p a b ab, spoke_difference k p a c ac]
  unfold det
  constructor <;> grind

#print axioms three_spokes
#print axioms spoke_difference
#print axioms cramer_coordinates
end Erdos132.PlaneTrilateration
