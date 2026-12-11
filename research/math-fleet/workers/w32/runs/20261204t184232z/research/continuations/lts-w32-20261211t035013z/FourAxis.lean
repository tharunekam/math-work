
namespace Fleet661

/-- A rational support prime rules out a doubled scalar distance on the same axis. -/
theorem rationalSupport_scalar_injective (p x y a b r : ℤ)
    (hp : ¬ p ∣ 2*r) (hx : p ∣ x-r) (hy : p ∣ y-r) (ha : p ∣ a)
    (he : (x-a)^2+b^2=(y-a)^2+b^2) : x=y := by
  by_contra hne
  have hf : (x-y)*(x+y-2*a)=0 := by linear_combination he
  have hs : x+y=2*a :=
    sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hne))
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  obtain ⟨w, hw⟩ := ha
  apply hp
  refine ⟨2*w-u-v, ?_⟩
  linear_combination hs-hu-hv+2*hw

/-- The two genuinely different block-coupled residual vectors have equal norms. -/
theorem fourAxis_equal_norm (b c l : ℤ) :
    (l+b*(c*l-1))^2+(1-c*l+b*l)^2 =
      (l-b*(c*l-1))^2+(1-c*l-b*l)^2 := by
  ring

/-- In the matching block the two constructed scalars have the same required residue. -/
theorem fourAxis_matching_residue {R : Type*} [CommRing R]
    (b c E t : R) (hb : b=0) (hE : E=1) (ht : 2*t=c) :
    2*(E*t)+2*b*c*(E*t)-b=c ∧ 2*(E*t)-2*b*c*(E*t)+b=c := by
  constructor
  · simpa [hb,hE] using ht
  · simpa [hb,hE] using ht

/-- In the differing block the two constructed scalars have opposite required residues. -/
theorem fourAxis_differing_residue {R : Type*} [CommRing R]
    (b c E t : R) (hE : E=0) :
    2*(E*t)+2*b*c*(E*t)-b= -b ∧ 2*(E*t)-2*b*c*(E*t)+b=b := by
  simp [hE]

/-- The explicit reflected edge has the same raw squared norm. -/
theorem fourAxis_reflection_distance (a b u v : ℤ) :
    ((-a)-(-u))^2+(b-v)^2=(a-u)^2+(b-v)^2 := by
  ring

end Fleet661
