import DiameterMatchingCrossings

namespace Erdos132.DiameterMatchingCrossings

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- Twice the projection onto the directed diameter in squared-distance units. -/
theorem chart_polar (a z x : Plane) : 2*longitudinal a z x =
    (dist a z)^2+(dist x a)^2-(dist x z)^2 := by
  simp only [longitudinal,Erdos132.DiameterArc.dist_sq_coords]
  ring

/-- The longitudinal and signed transverse coordinates form a scaled isometry. -/
theorem chart_distance (a z p q : Plane) :
    (longitudinal a z p-longitudinal a z q)^2+(side a z p-side a z q)^2 =
      (dist a z)^2*(dist p q)^2 := by
  simp only [longitudinal,side,Erdos132.DiameterArc.dist_sq_coords]
  ring

private theorem upper_equal {x y u v s t : ℝ} (x0 : 0 < x) (xu : x ≤ u)
    (y0 : 0 < y) (v0 : 0 < v) (s0 : 0 < s) (t0 : t ≤ 0)
    (same : x^2+y^2=u^2+v^2)
    (far : (x-s)^2+(y-t)^2 ≤ (u-s)^2+(v-t)^2) : x=u ∧ y=v := by
  have ex : x=u := by
    by_contra ne
    have lt := lt_of_le_of_ne xu ne
    have x2 := (sq_lt_sq₀ x0.le (x0.le.trans xu)).mpr lt
    have vy : v<y := by
      by_contra! h
      have y2 := (sq_le_sq₀ y0.le v0.le).mpr h
      linarith only [same,x2,y2]
    have dx := mul_pos (sub_pos.mpr lt) s0
    have dy := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr vy.le) t0
    nlinarith only [same,far,dx,dy]
  have eq : y^2=v^2 := by rw [ex] at same; linarith only [same]
  exact ⟨ex,le_antisymm ((sq_le_sq₀ y0.le v0.le).mp eq.le)
    ((sq_le_sq₀ v0.le y0.le).mp eq.ge)⟩

/-- On the same open side of a diameter, two sites with mates on the
opposite side cannot be at the same distance from the pinned endpoint. -/
theorem same_side_equal {D : ℝ} {a z b c bm cm : Plane}
    (az : dist a z=D) (D0 : 0<D) (b0 : 0<longitudinal a z b) (c0 : 0<longitudinal a z c)
    (bm0 : 0<longitudinal a z bm) (cm0 : 0<longitudinal a z cm)
    (mb : dist b bm=D) (mc : dist c cm=D)
    (boundB : dist c bm ≤ D) (boundC : dist b cm ≤ D)
    (bs : side a z b * side a z bm ≤ 0) (cs : side a z c * side a z cm ≤ 0)
    (half : 0 < side a z b * side a z c) (equal : dist a b=dist a c) : b=c := by
  let X := longitudinal a z
  let Y := side a z
  have norm (p : Plane) : (X p)^2+(Y p)^2 = D^2*(dist a p)^2 := by
    have chart := chart_distance a z p a
    have xa : longitudinal a z a=0 := by simp [longitudinal]
    have ya : side a z a=0 := by simp [side]
    simpa only [X,Y,xa,ya,sub_zero,az,dist_comm p a] using chart
  have ordered (p q m : Plane) (xp : 0<X p) (before : X p ≤ X q) (xm : 0<X m)
      (ys : 0<Y p*Y q) (ym : Y q*Y m≤0)
      (rad : dist a p=dist a q) (diam : dist q m=D) (upper : dist p m≤D) :
      X p=X q ∧ Y p=Y q := by
    have equalNorm : (X p)^2+(Y p)^2 = (X q)^2+(Y q)^2 := by rw [norm,norm,rad]
    have distBound : (X p-X m)^2+(Y p-Y m)^2 ≤ (X q-X m)^2+(Y q-Y m)^2 := by
      change (longitudinal a z p-longitudinal a z m)^2+(side a z p-side a z m)^2 ≤
        (longitudinal a z q-longitudinal a z m)^2+(side a z q-side a z m)^2
      rw [chart_distance,chart_distance,diam]
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg D0.le).mpr upper) (sq_nonneg _)
    rcases mul_pos_iff.mp ys with ⟨yp,yq⟩|⟨yp,yq⟩
    · have neg : Y m≤0 := by by_contra! pos; exact (not_lt_of_ge ym) (mul_pos yq pos)
      exact upper_equal xp before yp yq xm neg equalNorm distBound
    · have pos : 0≤Y m := by by_contra! neg; exact (not_lt_of_ge ym) (mul_pos_of_neg_of_neg yq neg)
      have h := upper_equal xp before (neg_pos.mpr yp) (neg_pos.mpr yq) xm (neg_nonpos.mpr pos)
        (by nlinarith only [equalNorm]) (by nlinarith only [distBound])
      exact ⟨h.1,neg_inj.mp h.2⟩
  have coords : X b=X c ∧ Y b=Y c := by
    rcases le_total (X b) (X c) with h|h
    · exact ordered b c cm b0 h cm0 half cs equal mc boundC
    · have reverse := ordered c b bm c0 h bm0 (by simpa [mul_comm] using half) bs equal.symm mb boundB
      exact ⟨reverse.1.symm,reverse.2.symm⟩
  by_contra ne
  have scale := chart_distance a z b c
  change (X b-X c)^2+(Y b-Y c)^2 = _ at scale
  rw [coords.1,coords.2,az] at scale
  have positive := mul_pos (sq_pos_of_pos D0) (sq_pos_of_pos (dist_pos.mpr ne))
  nlinarith only [scale,positive]

private def flip {k : ℕ} (e : Fin k × Bool) : Fin k × Bool := (e.1,!e.2)

/-- In a family of disjoint diameters, the endpoints of all the other
diameters supply at most two neighbors of any one length at each endpoint. -/
theorem matched_degree {k : ℕ} {A : Finset Plane} {D : ℝ}
    (g : (Fin k × Bool) ↪ Plane) (D0 : 0<D) (inside : ∀ i, g i ∈ A)
    (pairs : ∀ i : Fin k, dist (g (i,false)) (g (i,true))=D)
    (upper : ∀ p ∈ A, ∀ q ∈ A, dist p q≤D) (u : Fin k × Bool) (d : ℝ) :
    ((univ : Finset (Fin k × Bool)).filter
      (fun e => e.1 ≠ u.1 ∧ dist (g u) (g e)=d)).card ≤ 2 := by
  classical
  let S := (univ : Finset (Fin k × Bool)).filter (fun e => e.1 ≠ u.1 ∧ dist (g u) (g e)=d)
  let a := g u
  let z := g (flip u)
  let Y (e : Fin k × Bool) := side a z (g e)
  let bin (e : Fin k × Bool) : Bool := decide (0<Y e)
  have diam (e : Fin k × Bool) : dist (g e) (g (flip e))=D := by
    rcases e with ⟨i,b⟩
    cases b
    · exact pairs i
    · exact (dist_comm _ _).trans (pairs i)
  have different {e f : Fin k × Bool} (h : e.1 ≠ f.1) : g e ≠ g f :=
    fun eq => h (congrArg Prod.fst (g.injective eq))
  have cross (e : Fin k × Bool) (h : e.1 ≠ u.1) : Y e * Y (flip e) < 0 :=
    separate (inside u) (inside (flip u)) (inside e) (inside (flip e)) (diam u) (diam e)
      (different h) (different (e:=e) (f:=flip u) h)
      (different (e:=flip e) (f:=u) h) (different (e:=flip e) (f:=flip u) h) upper
  have positive (e : Fin k × Bool) (h : e.1 ≠ u.1) : 0<longitudinal a z (g e) := by
    have eq := chart_polar a z (g e)
    have nz := sq_pos_of_pos (dist_pos.mpr (different (e:=e) (f:=u) h))
    have le := (sq_le_sq₀ dist_nonneg D0.le).mpr (upper (g e) (inside e) z (inside (flip u)))
    change dist (g e) (g u) ^ 2>0 at nz
    change dist (g e) a ^ 2>0 at nz
    rw [show dist a z=D from diam u] at eq
    nlinarith only [eq,nz,le]
  have one : Set.InjOn bin (S : Set (Fin k × Bool)) := by
    intro e he f hf same
    obtain ⟨es,ed⟩ := (mem_filter.mp he).2
    obtain ⟨fs,fd⟩ := (mem_filter.mp hf).2
    have esign := cross e es
    have fsign := cross f fs
    have half : 0<Y e*Y f := by
      by_cases epos : 0<Y e
      · by_cases fpos : 0<Y f
        · exact mul_pos epos fpos
        · simp [bin,epos,fpos] at same
      · by_cases fpos : 0<Y f
        · simp [bin,epos,fpos] at same
        · have en : Y e<0 := lt_of_le_of_ne (le_of_not_gt epos) (fun h => by
            rw [h,zero_mul] at esign; exact (lt_irrefl 0) esign)
          have fn : Y f<0 := lt_of_le_of_ne (le_of_not_gt fpos) (fun h => by
            rw [h,zero_mul] at fsign; exact (lt_irrefl 0) fsign)
          exact mul_pos_of_neg_of_neg en fn
    apply g.injective
    exact same_side_equal (diam u) D0 (positive e es) (positive f fs)
      (positive (flip e) es) (positive (flip f) fs) (diam e) (diam f)
      (upper _ (inside f) _ (inside (flip e))) (upper _ (inside e) _ (inside (flip f)))
      esign.le fsign.le half (ed.trans fd.symm)
  calc
    S.card = (S.image bin).card := (card_image_of_injOn one).symm
    _ ≤ (univ : Finset Bool).card := card_le_card (subset_univ _)
    _ = 2 := by decide

theorem critical_matched_degree {A : Finset Plane} (size : A.card=13) (levels : (spectrum A).card=7)
    (few : (rareDistances A).card ≤ 2) (noTen : ¬∃ B ⊆ A, B.card=10 ∧ (spectrum B).card ≤ 6) :
    ∃ D : ℝ, 0<D ∧ pairMultiplicity A D=4 ∧ ∃ g : (Fin 4 × Bool) ↪ Plane,
      (∀ e, g e∈A) ∧ (∀ i, dist (g (i,false)) (g (i,true))=D) ∧
      ∀ u d, ((univ : Finset (Fin 4 × Bool)).filter
        (fun e => e.1 ≠ u.1 ∧ dist (g u) (g e)=d)).card ≤ 2 := by
  obtain ⟨D,_,pos,_,_,md,_,_,_,upper,_,g,inside,diam,_,_⟩ :=
    Erdos132.ThirteenDiameterMatching.critical_exposed size levels few noTen
  have pairs (i : Fin 4) : dist (g (i,false)) (g (i,true))=D := diam (i,false)
  exact ⟨D,pos,md,g,inside,pairs,matched_degree g pos inside pairs upper⟩

end Erdos132.DiameterMatchingCrossings
#print axioms Erdos132.DiameterMatchingCrossings.same_side_equal
#print axioms Erdos132.DiameterMatchingCrossings.matched_degree
#print axioms Erdos132.DiameterMatchingCrossings.critical_matched_degree
