import DiameterObserverWindows
import RegularRootCovers
import RegularChordRealParts

noncomputable section
namespace Erdos132.DiameterObserverReflection
open Finset
open Erdos132.RegularRootParameters (direction powerRoots)
open Erdos132.RegularChordOrder (angle sqChord count crossSpectrum)
open scoped Classical ComplexConjugate

def relativePhase (w : ℂ) : ℂ := conj (w/(‖w‖:ℂ))

theorem phase_power {w : ℂ} {n : ℕ} (wn : w≠0) (root : (w/conj w)^n=1) :
    (relativePhase w)^(2*n)=1 := by
  have rn : (‖w‖:ℂ)≠0 := by exact_mod_cast (norm_ne_zero_iff.mpr wn)
  have cn : conj w≠0 := map_ne_zero _ wn
  have normprod : w*conj w=(‖w‖:ℂ)^2 := by simpa only [Complex.ofReal_pow] using Complex.mul_conj' w
  have sq : (w/(‖w‖:ℂ))^2=w/conj w := by
    rw [div_pow]
    apply (div_eq_div_iff (pow_ne_zero _ rn) cn).mpr
    calc
      w^2*conj w=w*(w*conj w) := by ring
      _ = _ := by rw [normprod]
  unfold relativePhase
  rw [←map_pow,pow_mul,sq,root,map_one]

theorem normalized_spoke_law {w z : ℂ} (wn : w≠0) (unit : ‖z‖=1) :
    dist z w^2=1+‖w‖^2-2*‖w‖*(relativePhase w*z).re := by
  have rn : (‖w‖:ℂ)≠0 := by exact_mod_cast (norm_ne_zero_iff.mpr wn)
  have phase : (‖w‖:ℂ)*relativePhase w=conj w := by
    unfold relativePhase
    rw [map_div₀,Complex.conj_ofReal]
    field_simp
  have re : ‖w‖*(relativePhase w*z).re=(conj w*z).re := by
    calc
      _ = ((‖w‖:ℂ)*(relativePhase w*z)).re := by simp
      _ = _ := by rw [←mul_assoc,phase]
  have raw : dist z w^2=‖z‖^2+‖w‖^2-2*(conj w*z).re := by
    simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [raw,unit]
  nlinarith only [re]

theorem saturated_spoke_image (T : Finset ℂ) (B : Finset ℝ) {w : ℂ} (wn : w≠0)
    (circle : ∀z∈T, ‖z‖=1) (size : T.card=2*B.card) (allowed : ∀z∈T, dist z w^2∈B) :
    T.image (fun z=>dist z w^2)=B := by
  classical
  have fiber := Erdos132.NearPerfectGeometry.saturated_fibers T B (fun z=>dist z w^2) allowed size
    (fun d _ => normalized_fiber_le_two T wn circle d)
  ext d
  constructor
  · intro hd
    obtain ⟨z,zt,rfl⟩ := Finset.mem_image.mp hd
    exact allowed z zt
  · intro hd
    have live : (T.filter (fun z=>dist z w^2=d)).Nonempty := Finset.card_pos.mp (by rw [fiber d hd]; decide)
    obtain ⟨z,hz⟩ := live
    obtain ⟨zt,hit⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_image.mpr ⟨z,zt,hit⟩

/-- Enumerate the actual squared spokes to a full root polygon. The parity
    is derived from the observer's measured reflection phase. -/
theorem full_spoke_spectrum (T : Finset ℂ) (n : ℕ) (w : ℂ) (hn : 2≤n) (wn : w≠0)
    (full : ∀ z : ℂ, z∈T ↔ z^n=1) (circle : ∀z∈T, ‖z‖=1) (phaseRoot : (w/conj w)^n=1) :
    ∃ p : ℕ, p≤1 ∧ T.image (fun z=>dist z w^2)=crossSpectrum n p 1 ‖w‖ := by
  classical
  have phases := Erdos132.RegularRootParameters.phase_cosets (by omega : 0<n) (relativePhase w)
    (phase_power wn phaseRoot)
  have identify (p : ℕ) (coset : (fun z : ℂ=>relativePhase w*z) '' powerRoots n=Set.range (direction n p)) :
      T.image (fun z=>dist z w^2)=crossSpectrum n p 1 ‖w‖ := by
    have measure (z : ℂ) (zt : z∈T) (j : Fin n) (eq : direction n p j=relativePhase w*z) :
        sqChord n p 1 ‖w‖ j.val=dist z w^2 := by
      have phaseRe : (relativePhase w*z).re=Real.cos (angle n p j.val) :=
        (congrArg Complex.re eq.symm).trans (Erdos132.RegularChordOrder.phase_re n p j.val)
      rw [normalized_spoke_law wn (circle z zt),phaseRe]
      unfold sqChord
      ring
    ext d
    constructor
    · intro hd
      obtain ⟨z,zt,rfl⟩ := Finset.mem_image.mp hd
      have ph : relativePhase w*z ∈ (fun u : ℂ=>relativePhase w*u) '' powerRoots n :=
        ⟨z,(full z).mp zt,rfl⟩
      rw [coset] at ph
      obtain ⟨j,hj⟩ := ph
      exact Finset.mem_image.mpr ⟨j.val,Finset.mem_range.mpr j.isLt,measure z zt j hj⟩
    · intro hd
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hd
      let j : Fin n := ⟨k,Finset.mem_range.mp hk⟩
      have ph : direction n p j∈(fun z : ℂ=>relativePhase w*z) '' powerRoots n := by
        rw [coset]
        exact ⟨j,rfl⟩
      obtain ⟨z,zr,hz⟩ := ph
      have zt : z∈T := (full z).mpr zr
      exact Finset.mem_image.mpr ⟨z,zt,(measure z zt j hz.symm).symm⟩
  rcases phases with aligned|offset
  · exact ⟨0,by decide,identify 0 aligned⟩
  · exact ⟨1,by decide,identify 1 offset⟩

/-- A noncentral observer of an entire regular 2m-gon with just m short
    squared hues, including the old m−1 short chords, is on its circle.
    No angular recurrence or choice of dihedral axis is an input. -/
theorem even_regular_observer_radius (m : ℕ) (many : 6≤m) (T : Finset ℂ) (B : Finset ℝ)
    (w : ℂ) (wn : w≠0) (full : ∀ z : ℂ, z∈T ↔ z^(2*m)=1) (circle : ∀z∈T, ‖z‖=1)
    (size : T.card=2*m) (bsize : B.card=m) (allowed : ∀z∈T, dist z w^2∈B)
    (old : chordWindow (2*m) 0 1 1 1 (m-1) ⊆ B) : ‖w‖=1 := by
  classical
  have fit : T.card=2*B.card := by rw [bsize,size]
  have live : T.Nonempty := Finset.card_pos.mp (by omega)
  have source := saturated_root_reflection T B wn live fit circle (fun z hz => (full z).mp hz) allowed
  obtain ⟨p,hp,spec⟩ := full_spoke_spectrum T (2*m) w (by omega) wn full circle source.1
  have physical := saturated_spoke_image T B wn circle fit allowed
  have bs : B=crossSpectrum (2*m) p 1 ‖w‖ := physical.symm.trans spec
  have wpos := norm_pos_iff.mpr wn
  have card := Erdos132.RegularChordOrder.cross_card (n:=2*m) (p:=p) (r:=(1:ℝ)) (s:=‖w‖)
    (by omega) hp zero_lt_one wpos
  have rows : count (2*m) p=m := by rw [←card,←bs,bsize]
  have only : p=1 := by
    by_contra ne
    have z : p=0 := by omega
    rw [z,Erdos132.RegularChordOrder.count_zero] at rows
    omega
  subst p
  have bwindow : B=chordWindow (2*m) 1 1 ‖w‖ 0 m := by
    rw [bs,Erdos132.RegularChordOrder.cross_image (by omega) (by decide)]
    unfold chordWindow
    simpa only [Nat.zero_add] using congrArg (fun len : ℕ =>
      (Finset.univ : Finset (Fin len)).image (fun i => sqChord (2*m) 1 1 ‖w‖ i.val)) rows
  apply radius_of_chord_windows (2*m) m 1 0 w (by omega) many (by decide) wpos
  · rw [Erdos132.RegularChordOrder.count_zero]
    omega
  · omega
  · exact bwindow ▸ old

/-- On a genuinely full regular 2m-gon, an off-center observer obeying the
    saturated short palette must already be one of the polygon vertices. -/
theorem even_regular_observer_is_vertex (m : ℕ) (many : 6≤m) (T : Finset ℂ) (B : Finset ℝ)
    (w : ℂ) (wn : w≠0) (full : ∀ z : ℂ, z∈T ↔ z^(2*m)=1) (circle : ∀z∈T, ‖z‖=1)
    (size : T.card=2*m) (bsize : B.card=m) (allowed : ∀z∈T, dist z w^2∈B)
    (old : chordWindow (2*m) 0 1 1 1 (m-1) ⊆ B) : w∈T := by
  have radius := even_regular_observer_radius m many T B w wn full circle size bsize allowed old
  let v : Fin (2*m) := ⟨1,by omega⟩
  let u := direction (2*m) 0 v
  have root : u^(2*m)=1 := by
    change u∈Erdos132.RegularRootParameters.powerRoots (2*m)
    rw [←Erdos132.RegularRootParameters.range_direction_zero (by omega)]
    exact ⟨v,rfl⟩
  have ut : u∈T := (full u).mpr root
  have re : u.re=Real.cos (angle (2*m) 0 1) := Erdos132.RegularChordOrder.phase_re (2*m) 0 1
  have d : dist u 1^2=sqChord (2*m) 0 1 1 1 := by
    rw [normalized_spoke_law (w:=1) one_ne_zero (circle u ut)]
    simp [relativePhase,re,sqChord] <;> ring
  have known : sqChord (2*m) 0 1 1 1∈chordWindow (2*m) 0 1 1 1 (m-1) :=
    Finset.mem_image.mpr ⟨(⟨0,by omega⟩ : Fin (m-1)),Finset.mem_univ _,by simp⟩
  have fit : T.card=2*B.card := by rw [size,bsize]
  have all := saturated_spoke_image T B wn circle fit allowed
  obtain ⟨t,ht,hit⟩ := Finset.mem_image.mp (all.symm ▸ old known)
  have squared : dist w t^2=dist u 1^2 := by rw [dist_comm w t,hit,d]
  have measured : dist w t=dist u 1 := by
    simpa only [Real.sqrt_sq (show 0≤dist w t from dist_nonneg),Real.sqrt_sq
      (show 0≤dist u (1:ℂ) from dist_nonneg)] using congrArg Real.sqrt squared
  exact (full w).mpr (root_of_old_chord (circle u ut) norm_one (circle t ht) radius root (one_pow _)
    ((full t).mp ht) measured)

end Erdos132.DiameterObserverReflection
#print axioms Erdos132.DiameterObserverReflection.phase_power
#print axioms Erdos132.DiameterObserverReflection.normalized_spoke_law
#print axioms Erdos132.DiameterObserverReflection.saturated_spoke_image
#print axioms Erdos132.DiameterObserverReflection.full_spoke_spectrum
#print axioms Erdos132.DiameterObserverReflection.even_regular_observer_radius
#print axioms Erdos132.DiameterObserverReflection.even_regular_observer_is_vertex
