import Mathlib

namespace Erdos132.SplitPaletteTags
abbrev Z := ZMod 8

theorem odd_square (a : Z) (ha : 4*a=4) : a^2=1 := by
  have h : ∀ x : Z, 4*x=4 → x^2=1 := by decide
  exact h a ha

theorem odd_sub_even_square (M a c : Z) (hM : 4*M=0)
    (ha : 4*a=4) (hc : 4*c=4) : (a-M*c)^2=1 := by
  have h : ∀ M a c : Z, 4*M=0 → 4*a=4 → 4*c=4 → (a-M*c)^2=1 := by decide
  exact h M a c hM ha hc

/-- Exact normalized chord residue at unequal valuation splits. -/
theorem unequal_split_unit (M a b c d D : Z) (hM : 4*M=0)
    (ha : 4*a=4) (hc : 4*c=4)
    (hp : a*b=D) (hq : c*d=D) :
    (a-M*c)*(M*b-d)= -(D*a*c) := by
  have ha2 := odd_square a ha
  have hc2 := odd_square c hc
  have hb : b=a*D := by
    calc
      b = a^2*b := by rw [ha2,one_mul]
      _ = a*(a*b) := by ring
      _ = a*D := by rw [hp]
  have hd : d=c*D := by
    calc
      d = c^2*d := by rw [hc2,one_mul]
      _ = c*(c*d) := by ring
      _ = c*D := by rw [hq]
  have e : M*b-d= -(a*c*D)*(a-M*c) := by
    rw [hb,hd]
    linear_combination (c*D)*ha2-(M*a*D)*hc2
  calc
    (a-M*c)*(M*b-d) = -(a*c*D)*(a-M*c)^2 := by rw [e]; ring
    _ = -(D*a*c) := by rw [odd_sub_even_square M a c hM ha hc]; ring

/-- Three pairwise chord residues multiply to the negative central
odd part, whenever all three are expressed by their tags. -/
theorem triple_product (a b c D : Z) (ha : 4*a=4) (hb : 4*b=4)
    (hc : 4*c=4) (hD : 4*D=4) :
    (-(D*a*b))*(-(D*b*c))*(-(D*a*c))= -D := by
  calc
    (-(D*a*b))*(-(D*b*c))*(-(D*a*c)) =
        -(D^2*D)*(a^2*b^2*c^2) := by ring
    _ = -D := by rw [odd_square a ha,odd_square b hb,odd_square c hc,odd_square D hD]; ring

theorem ratio_product (D x y z : Z) (hD : 4*D=4)
    (h : x*y*z= -D) : (x*D)*(y*D)*(z*D)= -1 := by
  calc
    (x*D)*(y*D)*(z*D) = (x*y*z)*(D^2*D) := by ring
    _ = -1 := by
      rw [h,odd_square D hD,one_mul]
      calc
        -D*D = -(D^2) := by ring
        _ = -1 := by rw [odd_square D hD]

theorem closed_coset_obstruction (H : Set Z) (D x y z : Z)
    (hD : 4*D=4) (h : x*y*z= -D)
    (close : ∀ u∈H, ∀ v∈H, u*v∈H) (noNeg : (-1:Z)∉H)
    (hx : x*D∈H) (hy : y*D∈H) (hz : z*D∈H) : False := by
  have mem := close _ (close _ hx _ hy) _ hz
  rw [ratio_product D x y z hD h] at mem
  exact noNeg mem

theorem common_mod_four_obstruction (D x y z : Z)
    (hD : 4*D=4) (hx : 2*x=2*D) (hy : 2*y=2*D) (hz : 2*z=2*D)
    (h : x*y*z= -D) : False := by
  have all : ∀ D x y z : Z, 4*D=4 → 2*x=2*D → 2*y=2*D →
      2*z=2*D → x*y*z= -D → False := by decide
  exact all D x y z hD hx hy hz h

end Erdos132.SplitPaletteTags
#print axioms Erdos132.SplitPaletteTags.odd_square
#print axioms Erdos132.SplitPaletteTags.odd_sub_even_square
#print axioms Erdos132.SplitPaletteTags.unequal_split_unit
#print axioms Erdos132.SplitPaletteTags.triple_product
#print axioms Erdos132.SplitPaletteTags.ratio_product
#print axioms Erdos132.SplitPaletteTags.closed_coset_obstruction
#print axioms Erdos132.SplitPaletteTags.common_mod_four_obstruction
