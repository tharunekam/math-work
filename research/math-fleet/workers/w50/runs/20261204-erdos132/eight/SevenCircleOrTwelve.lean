import SevenSpanningRows
import SevenAnchorTwelve
import SevenIsolatedAnchors

namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Erdos132.Seven Finset EuclideanGeometry
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

set_option maxHeartbeats 1200000 in
/-- Seven planar sites using three specified distances either lie on a circle,
or their shortest distance occurs at least twelve times. -/
theorem seven_circle_or_twelve (A : Finset Plane) (hn : A.card=7)
    {a b D : ℝ} (ha : 0<a) (hab : a<b) (hbD : b<D)
    (spec : ∀ x ∈ A, ∀ y ∈ A, x≠y → dist x y=a ∨ dist x y=b ∨ dist x y=D) :
    (∃ C : Sphere Plane, ∀ x ∈ A, x∈C) ∨ 12≤pairMultiplicity A a := by
  classical
  have upper (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) : dist x y≤D := by
    by_cases h : x=y
    · rw [h,dist_self]
      linarith
    · rcases spec x hx y hy h with v|v|v <;> linarith
  by_cases span : ∀ x ∈ A, ∃ y ∈ A, dist x y=D
  · exact Or.inl (seven_spanning_circle A hn ha hab hbD upper span spec)
  right
  push_neg at span
  obtain ⟨o,ho,isolated⟩ := span
  have upperSq (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) : sqDist x y≤D^2 :=
    pow_le_pow_left₀ dist_nonneg (upper x hx y hy) 2
  have iso (z : Plane) (hz : z∈A) (_ : z≠o) : sqDist o z<D^2 :=
    pow_lt_pow_left₀ (lt_of_le_of_ne (upper o ho z hz) (isolated z hz)) dist_nonneg (by decide)
  obtain ⟨x,hx,y,hy,z,hz,xo,yo,zo,xy,xz,yz,ox',oy',oz',xy',xz',yz'⟩ :=
    seven_isolated_anchors A hn (D^2) upperSq o ho iso
  let q : Fin 4 → Plane := ![o,x,y,z]
  have qi : Function.Injective q := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact (xo he).elim | exact (yo he).elim | exact (zo he).elim
      | exact (xy he).elim | exact (xz he).elim | exact (yz he).elim
      | exact (xo he.symm).elim | exact (yo he.symm).elim | exact (zo he.symm).elim
      | exact (xy he.symm).elim | exact (xz he.symm).elim | exact (yz he.symm).elim
  have qm (i : Fin 4) : q i∈A := by fin_cases i <;> first | exact ho | exact hx | exact hy | exact hz
  have flip {p r : Plane} (h : sqDist p r<D^2) : sqDist r p<D^2 := by
    simpa only [sqDist,dist_comm r p] using h
  have avoid (i j : Fin 4) (ne : i≠j) : sqDist (q i) (q j)<D^2 := by
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact ox' | exact oy' | exact oz' | exact xy' | exact xz' | exact yz'
      | exact flip ox' | exact flip oy' | exact flip oz' | exact flip xy' | exact flip xz' | exact flip yz'
  let s := a^2
  let t := b^2/s
  let u := D^2/s
  have hs : 0<s := sq_pos_of_pos ha
  have ht : 1<t := by
    apply (lt_div_iff₀ hs).mpr
    change 1*a^2<b^2
    nlinarith
  have hu : t<u := by
    apply (div_lt_div_iff_of_pos_right hs).mpr
    nlinarith
  have eb : s*t=b^2 := by dsimp [t]; field_simp
  have ed : s*u=D^2 := by dsimp [u]; field_simp
  have lengths (p r : Plane) (hp : p∈A) (hr : r∈A) (ne : p≠r) :
      sqDist p r=s ∨ sqDist p r=s*t ∨ sqDist p r=s*u := by
    rw [eb,ed]
    rcases spec p hp r hr ne with h|h|h
    · exact Or.inl (congrArg (fun w : ℝ => w^2) h)
    · exact Or.inr (Or.inl (congrArg (fun w : ℝ => w^2) h))
    · exact Or.inr (Or.inr (congrArg (fun w : ℝ => w^2) h))
  have aSmall (i j : Fin 4) (ne : i≠j) : sqDist (q i) (q j)=s ∨ sqDist (q i) (q j)=s*t := by
    rcases lengths _ _ (qm i) (qm j) (qi.ne ne) with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact ((avoid i j ne).ne (h.trans ed)).elim
  have h := four_anchor_seven_short A hn q qi qm hs ht hu aSmall lengths
  simpa only [s,Real.sqrt_sq ha.le] using h

end Erdos132.DiameterSeparation
#print axioms Erdos132.DiameterSeparation.seven_circle_or_twelve
