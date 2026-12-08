import Mathlib

namespace Erdos132.MixedTriangleResidue

def sq {K V : Type*} [CommRing K] (P : V → K × K) (i j : V) : K :=
  ((P i).1 - (P j).1)^2 + ((P i).2 - (P j).2)^2

def area {K V : Type*} [CommRing K] (P : V → K × K) (a b c : V) : K :=
  ((P b).1-(P a).1)*((P c).2-(P a).2) -
    ((P b).2-(P a).2)*((P c).1-(P a).1)

def delta {K V : Type*} [CommRing K] (D : V → V → K) (a b c : V) : K :=
  4*D a b*D a c-(D a b+D a c-D b c)^2

def cross {K V : Type*} [CommRing K] (D : V → V → K) (a b c d : V) : K :=
  D a d+D b c-D a c-D b d

def mixed {K V : Type*} [CommRing K] (D : V → V → K)
    (a b c d e f : V) : K :=
  cross D a b d e * cross D a c d f -
    cross D a b d f * cross D a c d e

theorem delta_factor {K V : Type*} [CommRing K]
    (P : V → K × K) (a b c : V) :
    delta (sq P) a b c = 4*area P a b c ^ 2 := by
  unfold delta sq area
  ring

/-- The mixed determinant is an explicit polynomial in cross distances.
It does not require a chosen common anchor or Cartesian coordinates in
the distance-label ring. -/
theorem mixed_factor {K V : Type*} [CommRing K]
    (P : V → K × K) (a b c d e f : V) :
    mixed (sq P) a b c d e f = 4*area P a b c * area P d e f := by
  unfold mixed cross sq area
  ring

theorem physical_square {K V : Type*} [CommRing K]
    (P : V → K × K) (a b c d e f : V) :
    mixed (sq P) a b c d e f ^ 2 =
      delta (sq P) a b c * delta (sq P) d e f := by
  rw [mixed_factor, delta_factor, delta_factor]
  ring

/-- The signed products for three triangles satisfy a second identity,
without dividing by any discriminant. -/
theorem physical_chain {K V : Type*} [CommRing K]
    (P : V → K × K) (a b c d e f g h i : V) :
    mixed (sq P) a b c d e f * mixed (sq P) d e f g h i =
      delta (sq P) d e f * mixed (sq P) a b c g h i := by
  rw [mixed_factor, mixed_factor, delta_factor, mixed_factor]
  ring

private theorem map_four {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : f (4 : R) = (4 : S) := by
  rw [show (4 : R) = 1 + 1 + 1 + 1 by ring]
  simp only [map_add, map_one]
  ring

/-- Descend polynomial identities through the original injective embedding
and then specialize through an arbitrary map, including a noninjective
residue map. No coordinate specialization is needed. -/
theorem specialize_square {R K F V : Type*}
    [CommRing R] [CommRing K] [CommRing F]
    (φ : R →+* K) (inj : Function.Injective φ) (ρ : R →+* F)
    (D : V → V → R) (P : V → K × K)
    (ht : ∀ i j, φ (D i j) = sq P i j) (a b c d e f : V) :
    mixed (fun i j => ρ (D i j)) a b c d e f ^ 2 =
      delta (fun i j => ρ (D i j)) a b c *
        delta (fun i j => ρ (D i j)) d e f := by
  have h : mixed D a b c d e f ^ 2 = delta D a b c * delta D d e f := by
    apply inj
    simpa [mixed,cross,delta,ht,map_four] using physical_square P a b c d e f
  simpa [mixed,cross,delta,map_four] using congrArg ρ h

theorem specialize_chain {R K F V : Type*}
    [CommRing R] [CommRing K] [CommRing F]
    (φ : R →+* K) (inj : Function.Injective φ) (ρ : R →+* F)
    (D : V → V → R) (P : V → K × K)
    (ht : ∀ i j, φ (D i j) = sq P i j) (a b c d e f g h i : V) :
    mixed (fun i j => ρ (D i j)) a b c d e f *
        mixed (fun i j => ρ (D i j)) d e f g h i =
      delta (fun i j => ρ (D i j)) d e f *
        mixed (fun i j => ρ (D i j)) a b c g h i := by
  have hc : mixed D a b c d e f * mixed D d e f g h i =
      delta D d e f * mixed D a b c g h i := by
    apply inj
    simpa [mixed,cross,delta,ht,map_four] using physical_chain P a b c d e f g h i
  simpa [mixed,cross,delta,map_four] using congrArg ρ hc

theorem square_class_transfer {F V : Type*} [Field F] (D : V → V → F)
    (a b c d e f : V) (hn : delta D a b c ≠ 0)
    (h : mixed D a b c d e f ^ 2 = delta D a b c * delta D d e f) :
    ∃ z : F, delta D d e f = delta D a b c * z^2 := by
  refine ⟨mixed D a b c d e f / delta D a b c, ?_⟩
  rw [div_pow,h]
  field_simp [hn] <;> ring

/-- In a residue field where 3 is nonsquare, the table cannot contain
both a nonzero equilateral triangle and a nonzero isosceles-right
triangle, even if its original coordinates are not in the label ring.
Only congruences of the six within-triangle labels are assumed. -/
theorem incompatible_triangles {F V : Type*} [Field F]
    (D : V → V → F) (a b c d e f : V) (t s : F)
    (h2 : (2 : F) ≠ 0) (ht : t ≠ 0) (hs : s ≠ 0)
    (hns : ∀ z : F, z^2 ≠ 3)
    (hab : D a b = t) (hac : D a c = t) (hbc : D b c = t)
    (hde : D d e = s) (hdf : D d f = s) (hef : D e f = 2*s)
    (h : mixed D a b c d e f ^ 2 = delta D a b c * delta D d e f) : False := by
  have hh : mixed D a b c d e f ^ 2 = 3*(2*t*s)^2 := by
    calc
      _ = delta D a b c * delta D d e f := h
      _ = _ := by rw [delta,delta,hab,hac,hbc,hde,hdf,hef]; ring
  apply hns (mixed D a b c d e f / (2*t*s))
  rw [div_pow,hh]
  field_simp [h2,ht,hs] <;> ring

set_option maxHeartbeats 4000000 in
theorem residue_seven_obstruction {R K V : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (inj : Function.Injective φ) (ρ : R →+* ZMod 7)
    (D : V → V → R) (P : V → K × K)
    (metric : ∀ i j, φ (D i j) = sq P i j)
    (a b c d e f : V) (t s : ZMod 7) (ht : t ≠ 0) (hs : s ≠ 0)
    (hab : ρ (D a b) = t) (hac : ρ (D a c) = t) (hbc : ρ (D b c) = t)
    (hde : ρ (D d e) = s) (hdf : ρ (D d f) = s) (hef : ρ (D e f) = 2*s) : False := by
  exact incompatible_triangles (fun i j => ρ (D i j)) a b c d e f t s
    (by decide) ht hs (by intro z; fin_cases z <;> decide)
    hab hac hbc hde hdf hef (specialize_square φ inj ρ D P metric a b c d e f)

end Erdos132.MixedTriangleResidue

#print axioms Erdos132.MixedTriangleResidue.delta_factor
#print axioms Erdos132.MixedTriangleResidue.mixed_factor
#print axioms Erdos132.MixedTriangleResidue.physical_square
#print axioms Erdos132.MixedTriangleResidue.physical_chain
#print axioms Erdos132.MixedTriangleResidue.specialize_square
#print axioms Erdos132.MixedTriangleResidue.specialize_chain
#print axioms Erdos132.MixedTriangleResidue.square_class_transfer
#print axioms Erdos132.MixedTriangleResidue.incompatible_triangles
#print axioms Erdos132.MixedTriangleResidue.residue_seven_obstruction
