import Mathlib

namespace W32PinnedCircle

theorem bucket_balance_identity (r s e : ℤ) :
    r*(r*s*(s-1)+2*e*s) - ((r*s+e)^2-r*(r*s+e)) =
      e*(r-e) := by ring

theorem two_line_lower (a b : ℝ) :
    (a+b)^2/4-(a+b)/2 ≤ (a*(a-1)+b*(b-1))/2 := by
  nlinarith [sq_nonneg (a-b)]

theorem mass_cap (k S L q : ℝ)
    (hk : 0 ≤ k) (hS : 0 < S) (hL : 0 ≤ L) (hq : 0 < q)
    (hMass : 4*q*L ≤ S)
    (hBudget : k*(S-2*q*L) ≤ 2*q*(S-L)) :
    k ≤ 4*q := by
  have hqL : 0 ≤ q*L := mul_nonneg hq.le hL
  by_contra! hbad
  have h₁ : 0 ≤ k*(S-4*q*L) := mul_nonneg hk (sub_nonneg.mpr hMass)
  have h₂ : 0 < (k-4*q)*S := mul_pos (sub_pos.mpr hbad) hS
  nlinarith

def A : Finset (ℤ × ℤ) := {(-17,-7),(13,18),(-10,22)}
def B : Finset (ℤ × ℤ) := {(1,45),(-11,25),(-48,-3)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2

theorem palette :
    A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
    (A.product B).image (fun z => sq z.1 z.2) =
      {13,397,793,868,1101,1119,1197,2092,2881} := by decide

def residues7 : Finset (ℕ × ℕ) :=
  ((Finset.range 7).product (Finset.range 7)).filter fun z =>
    ((z.1 ∈ ({2,4} : Finset ℕ)) ↔ z.2 ∉ ({1,6} : Finset ℕ)) ∧
      (11-z.1)*(11-z.2)%7 = 6

def residues13 : Finset (ℕ × ℕ) :=
  ((Finset.range 13).product (Finset.range 13)).filter fun z =>
    ((z.1 ∈ ({1,9,10,11} : Finset ℕ)) ↔ z.2 ∉ ({3,6,7,8} : Finset ℕ)) ∧
      (14-z.1)*(24-z.2)%13 = 12

theorem residue_counts : residues7.card = 1 ∧ residues13.card = 1 := by decide

theorem strict_circle_comparison :
    (3^3*2092^3 : ℕ) < 91^6 ∧ 91^6 ≤ (4*2092)^3 := by decide

end W32PinnedCircle
