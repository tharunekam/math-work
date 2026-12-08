import Mathlib

namespace Erdos132.DiameterTriangleOrbits

/-- Vertical coordinate in units of sqrt(3); anchors (0,0),(1,0),(1/2,1/2). -/
def q (x y : ℝ) : ℝ := x^2 + 3*y^2
def a (x y : ℝ) : ℝ := q x y
def b (x y : ℝ) : ℝ := q (x-1) y
def c (x y : ℝ) : ℝ := q (x-1/2) (y-1/2)

theorem triangle_trace (x y : ℝ) :
    3*((a x y)^2+(b x y)^2+(c x y)^2) -
      (a x y+b x y+c x y)^2 = 2*(a x y+b x y+c x y-1) := by
  unfold a b c q
  ring

theorem radii_injective (x y u v : ℝ)
    (ha : a x y=a u v) (hb : b x y=b u v) (hc : c x y=c u v) :
    x=u ∧ y=v := by
  unfold a b c q at *
  constructor
  · linear_combination (ha-hb)/2
  · linear_combination (ha-2*hc+hb)/6

theorem difference_trace (x y u v : ℝ) :
    3*((a x y-a u v)^2+(b x y-b u v)^2+(c x y-c u v)^2) -
      ((a x y-a u v)+(b x y-b u v)+(c x y-c u v))^2 =
      6*q (x-u) (y-v) := by
  unfold a b c q
  ring

/-- Dyadic gap hypothesis is the elementary gap property of powers of two. -/
theorem unique_large_length (r t : ℝ) (hr : 1/2<r) (hr' : r<1)
    (ht : 1/2<t) (ht' : t<1)
    (hgap : r=t ∨ 2*r≤t ∨ 2*t≤r) : r=t := by
  rcases hgap with h | h | h
  · exact h
  · linarith
  · linarith

theorem two_largest_radii (r s t L : ℝ) (hL : L<1)
    (hr : r=L ∨ 2*r≤L) (hs : s=L ∨ 2*s≤L) (ht : t=L ∨ 2*t≤L)
    (hrs : 1≤r+s) (hrt : 1≤r+t) (hst : 1≤s+t) :
    (r=L ∧ s=L) ∨ (r=L ∧ t=L) ∨ (s=L ∧ t=L) := by
  rcases hr with hr | hr <;> rcases hs with hs | hs <;>
    rcases ht with ht | ht <;>
    first
    | exact Or.inl ⟨hr,hs⟩
    | exact Or.inr (Or.inl ⟨hr,ht⟩)
    | exact Or.inr (Or.inr ⟨hs,ht⟩)
    | exfalso; linarith

theorem repeated_radius_trace (R S : ℝ)
    (h : 3*(R^2+R^2+S^2)-(R+R+S)^2=2*(R+R+S-1)) :
    (R-S)^2=2*R+S-1 := by
  linear_combination h/2

theorem unique_small_radius (R S T : ℝ) (hs : S≤R) (ht : T≤R)
    (hS : (R-S)^2=2*R+S-1) (hT : (R-T)^2=2*R+T-1) :
    S=T := by
  have hp : (S-T)*(S+T-2*R-1)=0 := by
    linear_combination hS-hT
  rcases mul_eq_zero.mp hp with h | h
  · exact sub_eq_zero.mp h
  · linarith

theorem changed_position_distance (x y u v R S : ℝ)
    (hzero : (a x y-a u v)+(b x y-b u v)+(c x y-c u v)=0)
    (hsq : (a x y-a u v)^2+(b x y-b u v)^2+(c x y-c u v)^2=
      2*(R-S)^2) :
    q (x-u) (y-v)=(R-S)^2 := by
  have h := difference_trace x y u v
  rw [hzero,hsq] at h
  nlinarith

theorem changed_position_below_diameter (R S : ℝ)
    (hR : R<1) (hS : 0≤S) (hle : S≤R) : (R-S)^2<1 := by
  have h0 : 0≤R-S := sub_nonneg.mpr hle
  have h1 : R-S<1 := by linarith
  nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+(R-S) by linarith)]

/-- Scale by the lower orbit unit before applying the residue map. -/
theorem changed_position_higher {A F : Type*} [CommRing A] [CommRing F]
    (f : A →+* F) (h3 : (3:F)=0) (R S D W : A)
    (hR : f R=1) (hS : f S=1) (hD : f D=0)
    (hW : W=2*R+S-D) : f W=0 := by
  calc
    f W = f (2*R+S-D) := congrArg f hW
    _ = 3 := by simp [hR,hS,hD] <;> ring
    _ = 0 := h3

theorem one_point_per_orbit {α β : Type*} [Fintype α] [Fintype β]
    (orbit : α → β) (d : α → α → ℝ) (higher : α → α → Prop)
    (hzero : ∀ i j, d i j=0 → i=j)
    (hpair : ∀ i j, orbit i=orbit j →
      d i j=0 ∨ (d i j<1 ∧ higher i j))
    (hdiam : ∀ i j, higher i j → d i j=1) :
    Fintype.card α≤Fintype.card β := by
  apply Fintype.card_le_of_injective orbit
  intro i j hij
  rcases hpair i j hij with h | ⟨hlt,hh⟩
  · exact hzero i j h
  · exact False.elim ((ne_of_lt hlt) (hdiam i j hh))

theorem two_orbits_plus_triangle (n outside orbits : ℕ)
    (hn : n=outside+3) (houtside : outside≤orbits) (horbits : orbits≤2) :
    n≤5 := by omega

end Erdos132.DiameterTriangleOrbits
#print axioms Erdos132.DiameterTriangleOrbits.triangle_trace
#print axioms Erdos132.DiameterTriangleOrbits.radii_injective
#print axioms Erdos132.DiameterTriangleOrbits.difference_trace
#print axioms Erdos132.DiameterTriangleOrbits.unique_large_length
#print axioms Erdos132.DiameterTriangleOrbits.two_largest_radii
#print axioms Erdos132.DiameterTriangleOrbits.repeated_radius_trace
#print axioms Erdos132.DiameterTriangleOrbits.unique_small_radius
#print axioms Erdos132.DiameterTriangleOrbits.changed_position_distance
#print axioms Erdos132.DiameterTriangleOrbits.changed_position_below_diameter
#print axioms Erdos132.DiameterTriangleOrbits.changed_position_higher
#print axioms Erdos132.DiameterTriangleOrbits.one_point_per_orbit
#print axioms Erdos132.DiameterTriangleOrbits.two_orbits_plus_triangle
