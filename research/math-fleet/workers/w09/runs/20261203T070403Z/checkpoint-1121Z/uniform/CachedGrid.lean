import FastDP
import ComponentBox
import CertifiedChoose

namespace MO121687.TopBox
open MO121687.TopOrder MO121687.GridDP
open Finset

def cachedGap (g d u v : ℕ) : ℤ :=
  let L := 2*u+v
  let c := MO121687.CertifiedChoose.choose
  (((g-1)^d*g^2*c L d : ℕ) : ℤ) -
    ((g^d*((g-u)*(g-v)*c L d + u*(g-v)*c (L-2) d +
      (g-u)*v*c (L-1) d + u*v*c (L-3) d) : ℕ) : ℤ)

theorem cachedGap_eq (g d u v : ℕ) : cachedGap g d u v = gap g d u v := by
  simp [cachedGap,gap,MO121687.CertifiedChoose.choose_eq,binom_eq_choose]

/-- Offset coordinates support the clipped rectangles in finite dimensions. -/
def certGap (g d a b h w : ℕ) (us vs : Array ℕ) : Bool :=
  MO121687.GridDP.Fast.check h w (fun i j =>
    (weight us i : ℤ) * weight vs j * cachedGap g d (a+i) (b+j))

theorem upperMass_of_certGap {g d a b h w : ℕ} {us vs : Array ℕ}
    (hc : certGap g d a b h w us vs = true) :
    UpperMass (range h ×ˢ range w) (fun z =>
      (weight us z.1 : ℚ) * (weight vs z.2 : ℚ) * (gap g d (a+z.1) (b+z.2) : ℚ)) := by
  have hh := MO121687.GridDP.Fast.upperMass_rat_of_check hc
  simpa only [Int.cast_mul,Int.cast_natCast,cachedGap_eq] using hh

theorem middle_hyper_upper_of_certGap {n s g d : ℕ} {us vs : Array ℕ}
    (hn : 229 ≤ n) (hs : s ≤ n-1) (hmid : n ≤ 2*s+1)
    (hdense : 34*(s-1) < 31*(n-1)) (hg : g ≤ 39)
    (hu : RefOK 229 229 114 g (weight us))
    (hv : RefOK 229 3893 650 g (weight vs))
    (href : certGap g d 0 0 (g+1) (g+1) us vs = true) :
    UpperMass (range (g+1) ×ˢ range (g+1))
      (fun z => (hyp n s g z.1 : ℚ)*(hyp n (2*n-2-2*s) g z.2 : ℚ)*
        (gap g d z.1 z.2 : ℚ)) := by
  refine upperMass_product_reweight (u:=fun i => (weight us i : ℚ))
    (v:=fun j => (weight vs j : ℚ)) (U:=fun i => (hyp n s g i : ℚ))
    (V:=fun j => (hyp n (2*n-2-2*s) g j : ℚ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact_mod_cast hu.1 i hi
  · intro i hi; exact_mod_cast hv.1 i hi
  · intro i hi; positivity
  · intro j hj; positivity
  · exact monotone_hyp_ratio_of_refOK (by decide) hn (by omega) (by omega) (by omega) hu
  · exact monotone_hyp_ratio_of_refOK (by decide) hn (by omega) (by omega) (by omega) hv
  · simpa only [Nat.zero_add] using upperMass_of_certGap href

end MO121687.TopBox
