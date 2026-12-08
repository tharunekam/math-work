import Mathlib

namespace Erdos132.ThreePaletteStar

theorem antipode {F : Type*} [Field F] (h3 : (3:F)=0) (r u : F)
    (hprod : r*u=1) (hchord : (r-1)*(u-1)=1) :
    r = -1 ∧ u = -1 := by
  have hs : r+u=1 := by linear_combination hprod-hchord
  have hsq : (r+1)*(r+1)=0 := by
    linear_combination r*hs-hprod+r*h3
  have hz : r+1=0 := (mul_eq_zero.mp hsq).elim id id
  constructor
  · linear_combination hz
  · linear_combination hs-hz+h3

theorem complementary {F : Type*} [CommRing F] (r u : F)
    (hprod : r*u=1) :
    (r-1)*(u-1)+(r+1)*(u+1)=4 := by
  linear_combination 2*hprod

theorem repeated_chord {F : Type*} [Field F] (r s u v b : F)
    (hr : r*u=1) (hs : s*v=1)
    (h1 : (r-1)*(u-1)=b) (h2 : (s-1)*(v-1)=b)
    (hne : r≠s) : (r-s)*(u-v)=b*(4-b) := by
  have hsum : r+u=2-b := by linear_combination hr-h1
  have hsum' : s+v=2-b := by linear_combination hs-h2
  have hroot : (r-s)*(r-v)=0 := by
    linear_combination r*hsum-r*hsum'+hs-hr
  have hrv : r=v := sub_eq_zero.mp ((mul_eq_zero.mp hroot).resolve_left (sub_ne_zero.mpr hne))
  have hus : u=s := by linear_combination hsum-hsum'-hrv
  calc
    _ = 4*(r*u)-(r+u)^2 := by rw [← hus, ← hrv]; ring
    _ = _ := by rw [hr, hsum]; ring

theorem forbidden_product {F : Type*} [Field F] (h3 : (3:F)=0)
    (r : F) (hr : r≠0) (h1 : r≠1) (hd : r≠1-r) :
    r*(1-r) ≠ 1 ∧ r*(1-r) ≠ r ∧ r*(1-r) ≠ 1-r := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hh : (r+1)*(r+1)=0 := by linear_combination -h+r*h3
    have hz : r+1=0 := (mul_eq_zero.mp hh).elim id id
    apply hd
    linear_combination 2*hz-h3
  · intro h
    have hh : r*r=0 := by linear_combination -h
    exact hr ((mul_eq_zero.mp hh).elim id id)
  · intro h
    have hh : (1-r)*(r-1)=0 := by linear_combination h
    rcases mul_eq_zero.mp hh with hh | hh
    · exact h1 (by linear_combination -hh)
    · exact h1 (sub_eq_zero.mp hh)

theorem triangle_trace {F : Type*} [CommRing F] (h3 : (3:F)=0)
    (x y : F) : x*y+(x-1)*(y-1)+(x+1)*(y+1) = -1 := by
  linear_combination (x*y+1)*h3

theorem two_cycle {F : Type*} [Field F] (a b c : F) (hne : a≠b)
    (hab : a*(b-c)=b^2) (hba : b*(a-c)=a^2) :
    c=a+b ∧ a^2+b^2=0 := by
  have hh : (b-a)*(c-(a+b))=0 := by linear_combination hab-hba
  have hc : c=a+b := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))
  refine ⟨hc, ?_⟩
  rw [hc] at hab
  linear_combination -hab

theorem three_cycle_impossible {F : Type*} [Field F] (h3 : (3:F)=0)
    (a b c : F) (ha : a≠0) (hb : b≠0) (hbc : b≠c)
    (hab : a*(b-c)=b^2) (hbc' : b*(c-a)=c^2)
    (hca : c*(a-b)=a^2) : False := by
  have hmul : a*(c^2-a*b)=0 := by linear_combination -c*hab+b*hca
  have hc2 : c^2=a*b := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)
  have hm : b*(c-2*a)=0 := by linear_combination hbc'+hc2
  have hc : c=2*a := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hb)
  have hcn : c = -a := by linear_combination hc+a*h3
  have hmb : a*(b-c)=0 := by
    rw [hcn] at hca ⊢
    linear_combination hca+a^2*h3
  exact hbc (sub_eq_zero.mp ((mul_eq_zero.mp hmb).resolve_left ha))

theorem trace_no_repeat {F : Type*} [Field F] (h3 : (3:F)=0)
    (r x z : F) (hr : r≠0) (h1 : r≠1) (hn : r≠ -1)
    (hx : x=1 ∨ x=r ∨ x=1-r) (hz : z=1 ∨ z=r ∨ z=1-r)
    (hs : x+x+z = -1) : False := by
  rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
  · exact one_ne_zero (show (1:F)=0 by linear_combination hs-h3)
  · exact hr (by linear_combination hs-h3)
  · exact h1 (by linear_combination -hs+h3)
  · exact hn (by linear_combination -hs+(r+1)*h3)
  · exact one_ne_zero (show (1:F)=0 by linear_combination hs-r*h3)
  · exact h1 (by linear_combination hs-h3)
  · exact hn (by linear_combination hs+(r-1)*h3)
  · exact hr (by linear_combination -hs+h3)
  · exact one_ne_zero (show (1:F)=0 by linear_combination hs+(r-1)*h3)

theorem cycle_choice {F : Type*} [Field F] (h3 : (3:F)=0)
    (a b c : F) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hA : a*(b-c)=b^2 ∨ a*(c-b)=c^2)
    (hB : b*(a-c)=a^2 ∨ b*(c-a)=c^2)
    (hC : c*(a-b)=a^2 ∨ c*(b-a)=b^2) :
    (c=a+b ∧ a^2+b^2=0) ∨ (b=a+c ∧ a^2+c^2=0) ∨
      (a=b+c ∧ b^2+c^2=0) := by
  rcases hA with hA | hA
  · rcases hB with hB | hB
    · exact Or.inl (two_cycle a b c hab hA hB)
    · rcases hC with hC | hC
      · exact False.elim (three_cycle_impossible h3 a b c ha hb hbc hA hB hC)
      · exact Or.inr (Or.inr (two_cycle b c a hbc hB hC))
  · rcases hC with hC | hC
    · exact Or.inr (Or.inl (two_cycle a c b hac hA hC))
    · rcases hB with hB | hB
      · exact False.elim (three_cycle_impossible h3 a c b ha hc hbc.symm hA hC hB)
      · exact Or.inr (Or.inr (two_cycle b c a hbc hB hC))

end Erdos132.ThreePaletteStar

#print axioms Erdos132.ThreePaletteStar.antipode
#print axioms Erdos132.ThreePaletteStar.complementary
#print axioms Erdos132.ThreePaletteStar.repeated_chord
#print axioms Erdos132.ThreePaletteStar.forbidden_product
#print axioms Erdos132.ThreePaletteStar.triangle_trace
#print axioms Erdos132.ThreePaletteStar.two_cycle
#print axioms Erdos132.ThreePaletteStar.three_cycle_impossible

#print axioms Erdos132.ThreePaletteStar.trace_no_repeat
#print axioms Erdos132.ThreePaletteStar.cycle_choice
