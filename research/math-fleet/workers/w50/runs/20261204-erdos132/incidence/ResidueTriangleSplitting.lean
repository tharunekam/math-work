import Mathlib

namespace W50.ResidueTriangleSplitting

/-- A unit reference discriminant, together with odd valuation of three,
excludes an exact equilateral triangle in the original metric field.
The mixed determinant identity is the explicit hypothesis; no Cartesian
coordinates in the valuation ring are needed. -/
theorem odd_ramification_excludes_equilateral {K : Type*} [Field K]
    (v : K → ℤ)
    (vmul : ∀ a b : K, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (d t m : K) (hd : d ≠ 0) (ht : t ≠ 0) (h3 : (3 : K) ≠ 0)
    (hu : v d = 0) (k : ℤ) (he : v (3 : K) = 2*k+1)
    (hm : m^2 = d*(3*t^2)) : False := by
  have htt : t*t ≠ 0 := mul_ne_zero ht ht
  have hthree : (3 : K)*(t*t) ≠ 0 := mul_ne_zero h3 htt
  have hn : m ≠ 0 := by
    intro h
    have hz : d*(3*t^2) = 0 := by
      rw [← hm, h]
      simp
    exact (mul_ne_zero hd (mul_ne_zero h3 (pow_ne_zero _ ht))) hz
  have hv := congrArg v hm
  simp only [pow_two] at hv
  rw [vmul m m hn hn, vmul d (3*(t*t)) hd hthree,
      vmul 3 (t*t) h3 htt, vmul t t ht ht, hu, he] at hv
  omega

/-- Every triangle of one nonzero norm in a nondegenerate binary
quadratic metric in characteristic three has zero oriented area. -/
theorem residue_triangle_collinear {K : Type*} [Field K]
    (c x y u v t : K) (hc : c ≠ 0) (h4 : (4 : K) ≠ 0)
    (h3 : (3 : K) = 0)
    (ha : x^2+c*y^2=t) (hb : u^2+c*v^2=t)
    (hab : (x-u)^2+c*(y-v)^2=t) :
    x*v-y*u = 0 := by
  have h : 4*c*(x*v-y*u)^2 =
      4*(x^2+c*y^2)*(u^2+c*v^2) -
       (x^2+c*y^2+ (u^2+c*v^2) - ((x-u)^2+c*(y-v)^2))^2 := by ring
  rw [ha,hb,hab] at h
  have hr : 4*t*t-(t+t-t)^2 = (3 : K)*t^2 := by ring
  rw [hr,h3,zero_mul] at h
  have hsq := (mul_eq_zero.mp h).resolve_left (mul_ne_zero h4 hc)
  rw [pow_two] at hsq
  exact (mul_eq_zero.mp hsq).elim id id

/-- Palette lower bound when a set of residue fibers must each contain
at least two true labels. The premise is deliberately independent of
any yet-unverified physical valuation instantiation. -/
theorem palette_lower_bound {L R : Type*} [DecidableEq L] [DecidableEq R]
    (ls : Finset L) (rs marked : Finset R) (rho : L → R)
    (hmark : marked ⊆ rs)
    (hmap : Set.MapsTo rho (↑ls : Set L) (↑rs : Set R))
    (hf : ∀ r ∈ rs, 1 + (if r ∈ marked then 1 else 0) ≤
      (ls.filter fun l => rho l = r).card) :
    rs.card + marked.card ≤ ls.card := by
  have hfilter : rs.filter (fun r => r ∈ marked) = marked := by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hmark h,h⟩⟩
  have hsum : (∑ r ∈ rs, if r ∈ marked then (1 : ℕ) else 0) = marked.card := by
    rw [← Finset.sum_filter, hfilter]
    simp
  calc
    rs.card + marked.card = ∑ r ∈ rs, (1 + (if r ∈ marked then 1 else 0)) := by
      rw [Finset.sum_add_distrib, hsum]
      simp
    _ ≤ ∑ r ∈ rs, (ls.filter fun l => rho l = r).card := Finset.sum_le_sum hf
    _ = ls.card := (Finset.card_eq_sum_card_fiberwise hmap).symm

end W50.ResidueTriangleSplitting

#print axioms W50.ResidueTriangleSplitting.odd_ramification_excludes_equilateral
#print axioms W50.ResidueTriangleSplitting.residue_triangle_collinear
#print axioms W50.ResidueTriangleSplitting.palette_lower_bound
