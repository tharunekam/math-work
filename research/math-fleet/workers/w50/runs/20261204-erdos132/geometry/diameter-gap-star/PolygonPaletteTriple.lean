import PolygonPaletteWitness

namespace Erdos132.PolygonPalette

/-- A chord-projection gap with midpoint phase u and angular step t. -/
theorem cosine_gap (u t : ℝ) :
    Real.cos (u-t/2)-Real.cos (u+t/2)=2*Real.sin u*Real.sin (t/2) := by
  rw [Real.cos_sub,Real.cos_add]
  ring

private theorem sine_pin {r K u v t : ℝ} (ht : 0<t) (ht' : t<Real.pi)
    (p₀ : K-2*r*Real.cos (u-t/2)=2-2*Real.cos (v-t/2))
    (p₁ : K-2*r*Real.cos (u+t/2)=2-2*Real.cos (v+t/2)) : r*Real.sin u=Real.sin v := by
  have input := congrArg (fun z : ℝ => r*z) (cosine_gap u t)
  have output := cosine_gap v t
  have positive := Real.sin_pos_of_pos_of_lt_pi (show 0<t/2 by linarith only [ht])
    (show t/2<Real.pi by linarith only [ht,ht'])
  have defect : (r*Real.sin u-Real.sin v)*Real.sin (t/2)=0 := by
    nlinarith only [p₀,p₁,input,output]
  exact sub_eq_zero.mp ((mul_eq_zero.mp defect).resolve_right positive.ne')

/-- Three actual ordered squared radial pins at equally spaced levels force both
the same angular phase and unit radial coordinate. The constant K may be arbitrary. -/
theorem matched_triple {r K u v t : ℝ} (hu : 0<u) (hu' : u<Real.pi)
    (hv : 0<v) (hv' : v<Real.pi) (ht : 0<t) (ht' : t<Real.pi)
    (p₀ : K-2*r*Real.cos (u-t/2)=2-2*Real.cos (v-t/2))
    (p₁ : K-2*r*Real.cos (u+t/2)=2-2*Real.cos (v+t/2))
    (p₂ : K-2*r*Real.cos ((u+t)+t/2)=2-2*Real.cos ((v+t)+t/2)) :
    u=v ∧ r=1 := by
  have first := sine_pin ht ht' p₀ p₁
  have middle : K-2*r*Real.cos ((u+t)-t/2)=2-2*Real.cos ((v+t)-t/2) := by
    rwa [show (u+t)-t/2=u+t/2 by ring,show (v+t)-t/2=v+t/2 by ring]
  have second := sine_pin ht ht' middle p₂
  have ratio : Real.sin (u+t)*Real.sin v=Real.sin u*Real.sin (v+t) := by
    calc
      Real.sin (u+t)*Real.sin v = Real.sin (u+t)*(r*Real.sin u) := by rw [first]
      _ = Real.sin u*(r*Real.sin (u+t)) := by ring
      _ = Real.sin u*Real.sin (v+t) := by rw [second]
  have same := sine_gap_rigid hu hu' hv hv' ht ht' ratio
  rw [←same] at first
  have zero : (r-1)*Real.sin u=0 := by nlinarith only [first]
  exact ⟨same,sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (Real.sin_pos_of_pos_of_lt_pi hu hu').ne')⟩

end Erdos132.PolygonPalette

#print axioms Erdos132.PolygonPalette.cosine_gap
#print axioms Erdos132.PolygonPalette.matched_triple
