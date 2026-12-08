import DiameterObserverEvenPolygon

noncomputable section
namespace Erdos132.DiameterObserverReflection
open Finset
open Erdos132.RegularRootParameters (direction powerRoots)
open Erdos132.RegularChordOrder (angle sqChord count)
open scoped Classical ComplexConjugate

/-- With only the identity missing from a regular root polygon, the
    fixed-point-free observer reflection must fix the missing identity. -/
theorem punctured_observer_real (T : Finset ℂ) (B : Finset ℝ) (n : ℕ) (w : ℂ)
    (wn : w≠0) (live : T.Nonempty) (full : ∀ z : ℂ, z∈T ↔ z^n=1 ∧ z≠1)
    (circle : ∀z∈T, ‖z‖=1) (size : T.card=2*B.card) (allowed : ∀z∈T, dist z w^2∈B) :
    relativePhase w=1 ∨ relativePhase w= -1 := by
  obtain ⟨power,mates⟩ := saturated_root_reflection T B wn live size circle (fun z h=>((full z).mp h).1) allowed
  let a := w/conj w
  have fixed : a=1 := by
    by_contra ne
    have atSite : a∈T := (full a).mpr ⟨power,ne⟩
    have eq : mirror w a=1 := by
      change a*conj a=1
      simpa only [circle a atSite,one_pow,Complex.ofReal_one] using Complex.mul_conj' a
    exact ((full _).mp (mates a atSite).1).2 eq
  have realw : w=conj w := calc
    _ = (w/conj w)*conj w := (div_mul_cancel₀ _ (map_ne_zero _ wn)).symm
    _ = _ := by change a*conj w=conj w; rw [fixed,one_mul]
  have imag : w.im=0 := by
    have same := congrArg Complex.im realw
    rw [Complex.conj_im] at same
    linarith
  have cast : (w.re:ℂ)=w := Complex.ext rfl (by simpa only [Complex.ofReal_im] using imag.symm)
  have norm : ‖w‖=|w.re| := by
    calc
      _ = ‖(w.re:ℂ)‖ := congrArg Norm.norm cast.symm
      _ = _ := by simp
  have nonzero : (‖w‖:ℂ)≠0 := by exact_mod_cast (norm_ne_zero_iff.mpr wn)
  rcases le_total 0 w.re with positive|negative
  · left
    have equal : w=(‖w‖:ℂ) := by rw [norm,abs_of_nonneg positive]; exact cast.symm
    have v : w/(‖w‖:ℂ)=1 := (congrArg (fun z:ℂ=>z/(‖w‖:ℂ)) equal).trans (div_self nonzero)
    rw [relativePhase,v,map_one]
  · right
    have equal : w= -(‖w‖:ℂ) := by rw [norm,abs_of_nonpos negative]; simpa using cast.symm
    have v : w/(‖w‖:ℂ)= -1 := by
      calc
        _ = (-(‖w‖:ℂ))/(‖w‖:ℂ) := congrArg (fun z:ℂ=>z/(‖w‖:ℂ)) equal
        _ = _ := by rw [neg_div,div_self nonzero]
    rw [relativePhase,v,map_neg,map_one]

/-- Removing 1 from the odd polygon gives precisely m projected cosines,
    those indexed 1 through m. Both directions are exact set coverage. -/
theorem punctured_cosines (m : ℕ) (positive : 0<m) (T : Finset ℂ)
    (full : ∀ z : ℂ, z∈T ↔ z^(2*m+1)=1 ∧ z≠1) :
    (∀ z∈T, ∃ j : Fin m, z.re=Real.cos (angle (2*m+1) 0 (j.val+1))) ∧
    (∀ j : Fin m, ∃ z∈T, z.re=Real.cos (angle (2*m+1) 0 (j.val+1))) := by
  let n := 2*m+1
  have np : 0<n := by dsimp [n]; omega
  have ng : 2≤n := by dsimp [n]; omega
  have half : n/2=m := by dsimp [n]; omega
  constructor
  · intro z zt
    obtain ⟨zr,zn⟩ := (full z).mp zt
    have inRange : z∈Set.range (direction n 0) := by
      rw [Erdos132.RegularRootParameters.range_direction_zero np]
      exact zr
    obtain ⟨k,eq⟩ := inRange
    have kn : k.val≠0 := fun h => zn (eq.symm.trans ((Erdos132.RegularRootParameters.direction_zero_eq_one np k).mpr h))
    obtain ⟨j,which,same⟩ := Erdos132.RegularChordOrder.representative (n:=n) (p:=0) ng (by decide) k.isLt
    have jp : 0<j.val := by have lt := k.isLt; rcases which with left|right <;> omega
    have upper := j.isLt
    rw [Erdos132.RegularChordOrder.count_zero,half] at upper
    let i : Fin m := ⟨j.val-1,by omega⟩
    have index : i.val+1=j.val := by dsimp [i]; omega
    refine ⟨i,?_⟩
    rw [index]
    exact (congrArg Complex.re eq.symm).trans ((Erdos132.RegularChordOrder.phase_re n 0 k.val).trans same.symm)
  · intro j
    let k : Fin n := ⟨j.val+1,by dsimp [n]; have lt := j.isLt; omega⟩
    let z := direction n 0 k
    have zr : z^n=1 := by
      change z∈powerRoots n
      rw [←Erdos132.RegularRootParameters.range_direction_zero np]
      exact ⟨k,rfl⟩
    have ne : z≠1 := fun eq => by
      have impossible := (Erdos132.RegularRootParameters.direction_zero_eq_one np k).mp eq
      change j.val+1=0 at impossible
      omega
    exact ⟨z,(full z).mpr ⟨zr,ne⟩,Erdos132.RegularChordOrder.phase_re n 0 k.val⟩

private def reverseSlot {m : ℕ} (i : Fin m) : Fin m := ⟨m-(i.val+1),by have lt := i.isLt; omega⟩

private theorem reverse_involution {m : ℕ} (i : Fin m) : reverseSlot (reverseSlot i)=i := by
  apply Fin.ext
  dsimp [reverseSlot]
  have lt := i.isLt
  omega

private theorem reverse_angle {m : ℕ} (i : Fin m) :
    angle (2*m+1) 1 (reverseSlot i).val=Real.pi-angle (2*m+1) 0 (i.val+1) := by
  have indices : (2*(reverseSlot i).val+1)+(2*(i.val+1)+0)=2*m+1 := by
    dsimp [reverseSlot]
    have lt := i.isLt
    omega
  have cast : (((2*(reverseSlot i).val+1:ℕ):ℝ))+(((2*(i.val+1)+0:ℕ):ℝ))=((2*m+1:ℕ):ℝ) := by
    exact_mod_cast indices
  have ne : ((2*m+1:ℕ):ℝ)≠0 := by positivity
  apply eq_sub_iff_add_eq.mpr
  unfold angle
  rw [←add_div,←add_mul,cast]
  field_simp [ne] <;> ring

private theorem image_window {m n p start : ℕ} {T : Finset ℂ} {w : ℂ} {r : ℝ}
    (cover : (∀ z∈T, ∃ j : Fin m, z.re=Real.cos (angle n 0 (j.val+1))) ∧
      (∀ j : Fin m, ∃ z∈T, z.re=Real.cos (angle n 0 (j.val+1))))
    (idx : Fin m→Fin m) (onto : Function.Surjective idx)
    (law : ∀ z∈T, ∀ j : Fin m, z.re=Real.cos (angle n 0 (j.val+1)) →
      dist z w^2=sqChord n p 1 r (start+(idx j).val)) :
    T.image (fun z=>dist z w^2)=chordWindow n p 1 r start m := by
  classical
  ext d
  constructor
  · intro h
    obtain ⟨z,zt,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,eq⟩ := cover.1 z zt
    exact Finset.mem_image.mpr ⟨idx j,Finset.mem_univ _,(law z zt j eq).symm⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,rfl⟩ := onto i
    obtain ⟨z,zt,eq⟩ := cover.2 j
    exact Finset.mem_image.mpr ⟨z,zt,law z zt j eq⟩

/-- For the punctured regular odd polygon the surviving spokes form a full angular
    window, starting after zero on the positive ray or ending before π on the negative ray. -/
theorem odd_punctured_observer_radius (m : ℕ) (many : 6≤m) (T : Finset ℂ) (B : Finset ℝ)
    (w : ℂ) (wn : w≠0) (full : ∀ z : ℂ, z∈T ↔ z^(2*m+1)=1 ∧ z≠1) (circle : ∀z∈T, ‖z‖=1)
    (size : T.card=2*m) (bsize : B.card=m) (allowed : ∀z∈T, dist z w^2∈B)
    (old : chordWindow (2*m+1) 0 1 1 1 (m-1) ⊆ B) : ‖w‖=1 := by
  let n := 2*m+1
  have ng : 2≤n := by dsimp [n]; omega
  have half : n/2=m := by dsimp [n]; omega
  have oldR : 1+(m-1)≤count n 0 := by rw [Erdos132.RegularChordOrder.count_zero,half]; omega
  have live : T.Nonempty := Finset.card_pos.mp (by omega)
  have fit : T.card=2*B.card := by rw [size,bsize]
  have exactSet := saturated_spoke_image T B wn circle fit allowed
  have cosines := punctured_cosines m (by omega) T full
  have wpos := norm_pos_iff.mpr wn
  rcases punctured_observer_real T B n w wn live full circle fit allowed with plus|minus
  · have value (z : ℂ) (zt : z∈T) (j : Fin m) (h : z.re=Real.cos (angle n 0 (j.val+1))) :
        dist z w^2=sqChord n 0 1 ‖w‖ (1+j.val) := by
      rw [normalized_spoke_law wn (circle z zt),plus,one_mul,h]
      simp only [sqChord,one_pow,one_mul,mul_one,Nat.add_comm 1 j.val]
    have window := image_window (w:=w) (r:=‖w‖) (n:=n) (p:=0) (start:=1) cosines id Function.surjective_id
      (by simpa only [id_eq] using value)
    have bw := exactSet.symm.trans window
    apply radius_of_chord_windows n m 0 1 w ng many (by decide) wpos oldR
    · rw [Erdos132.RegularChordOrder.count_zero,half]; omega
    · exact bw ▸ old
  · have value (z : ℂ) (zt : z∈T) (j : Fin m) (h : z.re=Real.cos (angle n 0 (j.val+1))) :
        dist z w^2=sqChord n 1 1 ‖w‖ (0+(reverseSlot j).val) := by
      rw [normalized_spoke_law wn (circle z zt),minus,neg_one_mul,Complex.neg_re,h]
      simp only [Nat.zero_add,sqChord]
      change _ = 1^2+‖w‖^2-2*1*‖w‖*Real.cos (angle (2*m+1) 1 (reverseSlot j).val)
      rw [reverse_angle,Real.cos_pi_sub]
      ring
    have window := image_window (w:=w) (r:=‖w‖) (n:=n) (p:=1) (start:=0) cosines reverseSlot
      (fun i=>⟨reverseSlot i,reverse_involution i⟩) value
    have bw := exactSet.symm.trans window
    apply radius_of_chord_windows n m 1 0 w ng many (by decide) wpos oldR
    · rw [Erdos132.RegularChordOrder.count_one]
      dsimp [n]; omega
    · exact bw ▸ old

/-- The only noncentral observer with the saturated short palette of a regular odd
    polygon missing 1 is that very missing vertex. -/
theorem odd_punctured_observer_eq_missing (m : ℕ) (many : 6≤m) (T : Finset ℂ) (B : Finset ℝ)
    (w : ℂ) (wn : w≠0) (full : ∀ z : ℂ, z∈T ↔ z^(2*m+1)=1 ∧ z≠1) (circle : ∀z∈T, ‖z‖=1)
    (size : T.card=2*m) (bsize : B.card=m) (allowed : ∀z∈T, dist z w^2∈B)
    (old : chordWindow (2*m+1) 0 1 1 1 (m-1) ⊆ B) : w=1 := by
  have radius := odd_punctured_observer_radius m many T B w wn full circle size bsize allowed old
  have fit : T.card=2*B.card := by rw [size,bsize]
  have live : T.Nonempty := Finset.card_pos.mp (by omega)
  have cosets := punctured_cosines m (by omega) T full
  obtain ⟨u,ut,re⟩ := cosets.2 ⟨0,by omega⟩
  have d : dist u 1^2=sqChord (2*m+1) 0 1 1 1 := by
    rw [normalized_spoke_law (w:=1) one_ne_zero (circle u ut)]
    change u.re=Real.cos (angle (2*m+1) 0 1) at re
    simp [relativePhase,re,sqChord]
  have known : sqChord (2*m+1) 0 1 1 1∈chordWindow (2*m+1) 0 1 1 1 (m-1) :=
    Finset.mem_image.mpr ⟨(⟨0,by omega⟩ : Fin (m-1)),Finset.mem_univ _,by simp⟩
  have all := saturated_spoke_image T B wn circle fit allowed
  obtain ⟨t,ht,hit⟩ := Finset.mem_image.mp (all.symm ▸ old known)
  have squared : dist w t^2=dist u 1^2 := by rw [dist_comm w t,hit,d]
  have measured : dist w t=dist u 1 := by
    simpa only [Real.sqrt_sq (show 0≤dist w t from dist_nonneg),Real.sqrt_sq
      (show 0≤dist u (1:ℂ) from dist_nonneg)] using congrArg Real.sqrt squared
  have root := root_of_old_chord (circle u ut) norm_one (circle t ht) radius ((full u).mp ut).1
    (one_pow _) ((full t).mp ht).1 measured
  have phases := punctured_observer_real T B (2*m+1) w wn live full circle fit allowed
  simp only [relativePhase,radius,Complex.ofReal_one,div_one] at phases
  rcases phases with pos|neg
  · simpa using congrArg (fun z:ℂ=>conj z) pos
  · have minus : w= -1 := by simpa using congrArg (fun z:ℂ=>conj z) neg
    rw [minus,pow_succ,pow_mul] at root
    norm_num at root

/-- A diameter-free observer outside the punctured polygon must be its center.
    The forbidden value is the longest old chord, attained also from the missing vertex. -/
theorem odd_punctured_diameter_free_center (m : ℕ) (many : 6≤m) (T : Finset ℂ) (B : Finset ℝ)
    (w : ℂ) (full : ∀ z : ℂ, z∈T ↔ z^(2*m+1)=1 ∧ z≠1) (circle : ∀z∈T, ‖z‖=1)
    (size : T.card=2*m) (bsize : B.card=m) (allowed : ∀z∈T, dist z w^2∈B)
    (old : chordWindow (2*m+1) 0 1 1 1 (m-1) ⊆ B)
    (noDiameter : ∀z∈T, dist z w^2≠sqChord (2*m+1) 0 1 1 m) : w=0 := by
  by_contra wn
  have missing := odd_punctured_observer_eq_missing m many T B w wn full circle size bsize allowed old
  let top : Fin m := ⟨m-1,by omega⟩
  have slot : top.val+1=m := by dsimp [top]; omega
  obtain ⟨u,ut,re⟩ := (punctured_cosines m (by omega) T full).2 top
  rw [slot] at re
  apply noDiameter u ut
  rw [missing,normalized_spoke_law (w:=1) one_ne_zero (circle u ut)]
  simp [relativePhase,re,sqChord]

end Erdos132.DiameterObserverReflection
#print axioms Erdos132.DiameterObserverReflection.punctured_observer_real
#print axioms Erdos132.DiameterObserverReflection.punctured_cosines
#print axioms Erdos132.DiameterObserverReflection.odd_punctured_observer_radius
#print axioms Erdos132.DiameterObserverReflection.odd_punctured_observer_eq_missing
#print axioms Erdos132.DiameterObserverReflection.odd_punctured_diameter_free_center
