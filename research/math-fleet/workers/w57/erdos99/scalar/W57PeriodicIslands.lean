import Mathlib

namespace W57.PeriodicIslands

/-- Subtracting the periodic centers in disjoint eroded islands before
adding arbitrary original island populations. Geometric count inputs
are hypotheses, not proved here. -/
theorem island_count (n outside inside q periodic removed rho rhoMax V L e c m E d pi : ℝ)
    (hn : n ≤ outside + inside + q)
    (hout : outside ≤ periodic - removed)
    (hperiodic : periodic ≤ rho*pi*d^2/4 + E)
    (hremoved : rho*(V-(e+c)*L) ≤ removed)
    (hinside : inside ≤ rhoMax*V+L/2+m) :
    n ≤ rho*pi*d^2/4+(rhoMax-rho)*V+E+(1/2+rho*(e+c))*L+m+q := by
  linarith only [hn,hout,hperiodic,hremoved,hinside]

/-- Retain the density-deficit penalty on the area outside the islands. -/
theorem deficit_upper (n rho rhoMax V L e c m E D pi k q : ℝ)
    (hrho : rho ≤ rhoMax) (hpi : 0 ≤ pi) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hk : k = rhoMax*pi/4)
    (hu : n ≤ rho*pi*(D+2*e)^2/4+(rhoMax-rho)*V+E+(1/2+rho*(e+c))*L+m+q) :
    n ≤ k*D^2+4*k*D*e+4*k*e^2-(rhoMax-rho)*(pi*D^2/4-V)
        +E+(1/2+rho*(e+c))*L+m+q := by
  have hpos : 0 ≤ pi*(D*e+e^2) := mul_nonneg hpi
    (add_nonneg (mul_nonneg hD he) (sq_nonneg e))
  have hmul := mul_le_mul_of_nonneg_right hrho hpos
  rw [hk]
  nlinarith only [hu,hmul]

/-- Global optimality is used only via a true cardinality lower bound. -/
theorem deficit_obstruction (n k D gamma rho rhoMax S V B : ℝ)
    (hl : 1+k*D^2+gamma*D ≤ n)
    (hu : n ≤ k*D^2-(rhoMax-rho)*(S-V)+B) :
    1+gamma*D+(rhoMax-rho)*(S-V) ≤ B := by
  linarith only [hl,hu]

/-- When the non-island area is a positive proportion of D^2,
a linear error budget forces an inverse-diameter density deficit. -/
theorem deficit_rate (rho rhoMax D beta area C : ℝ)
    (hD : 0 < D) (hb : 0 < beta) (hrho : rho ≤ rhoMax)
    (ha : beta*D^2 ≤ area)
    (hbound : (rhoMax-rho)*area ≤ C*D) :
    rhoMax-rho ≤ C/(beta*D) := by
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hrho)
  have h2 : (rhoMax-rho)*(beta*D)*D ≤ C*D := by
    nlinarith only [h1,hbound]
  apply (le_div_iff₀ (mul_pos hb hD)).2
  exact le_of_mul_le_mul_right h2 hD

#print axioms island_count
#print axioms deficit_upper
#print axioms deficit_obstruction
#print axioms deficit_rate

end W57.PeriodicIslands
