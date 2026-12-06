import ThirteenDiameterMatching

namespace Erdos132.DiameterMatchingCrossings

open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.ThirteenDiameterMatching (mate)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

def longitudinal (a b p : Plane) : ℝ := (b 0-a 0)*(p 0-a 0)+(b 1-a 1)*(p 1-a 1)
def side (a b p : Plane) : ℝ := (b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)

private theorem polar (a b p : Plane) : 2*longitudinal a b p =
    (dist a b)^2 + (dist p a)^2 - (dist p b)^2 := by
  simp only [longitudinal,Erdos132.DiameterArc.dist_sq_coords]
  ring

private theorem pythagoras (a b p q : Plane) :
    (longitudinal a b p-longitudinal a b q)^2+(side a b p-side a b q)^2 =
      (dist a b)^2*(dist p q)^2 := by
  simp only [longitudinal,side,Erdos132.DiameterArc.dist_sq_coords]
  ring

private theorem taller {L x y q v : ℝ} (q0 : 0 < q) (qL : q < L) (up : 0 ≤ v) (tall : v ≤ y)
    (diskA : x^2+y^2 ≤ L^2) (diskB : (x-L)^2+y^2 ≤ L^2) :
    (x-q)^2+(y-v)^2 < L^2 := by
  have vertical : (y-v)^2 ≤ y^2 :=
    (sq_le_sq₀ (sub_nonneg.mpr tall) (up.trans tall)).mpr (sub_le_self _ up)
  rcases le_or_gt q x with h|h
  · have horizontal : (x-q)^2 < x^2 :=
      (sq_lt_sq₀ (sub_nonneg.mpr h) (q0.le.trans h)).mpr (by linarith only [q0])
    linarith only [horizontal,vertical,diskA]
  · have horizontal : (q-x)^2 < (L-x)^2 :=
      (sq_lt_sq₀ (sub_nonneg.mpr h.le) (sub_nonneg.mpr (h.trans qL).le)).mpr
        (by linarith only [qL])
    nlinarith only [horizontal,vertical,diskB]

private theorem upper_half {L x y q v : ℝ} (x0 : 0 < x) (xL : x < L) (q0 : 0 < q) (qL : q < L)
    (yu : 0 ≤ y) (vu : 0 ≤ v)
    (xa : x^2+y^2 ≤ L^2) (xb : (x-L)^2+y^2 ≤ L^2)
    (qa : q^2+v^2 ≤ L^2) (qb : (q-L)^2+v^2 ≤ L^2) :
    (x-q)^2+(y-v)^2 < L^2 := by
  rcases le_total v y with h|h
  · exact taller q0 qL vu h xa xb
  · have bound := taller x0 xL yu h qa qb
    nlinarith only [bound]

/-- Distinct diameters with disjoint endpoints cross properly. This determinant
form supplies strict endpoint separation without choosing a circular ordering. -/
theorem separate {A : Finset Plane} {D : ℝ} {a b p q : Plane}
    (ha : a ∈ A) (hb : b ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (ab : dist a b = D) (pq : dist p q = D)
    (pa : p ≠ a) (pb : p ≠ b) (qa : q ≠ a) (qb : q ≠ b)
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    side a b p * side a b q < 0 := by
  have D0 : 0 ≤ D := ab ▸ dist_nonneg
  have sqBound (x y : Plane) (hx : x ∈ A) (hy : y ∈ A) : (dist x y)^2 ≤ D^2 :=
    (sq_le_sq₀ dist_nonneg D0).mpr (upper x hx y hy)
  have interior (x : Plane) (hx : x ∈ A) (na : x ≠ a) (nb : x ≠ b) :
      0 < longitudinal a b x ∧ longitudinal a b x < D^2 := by
    have law := polar a b x
    rw [ab] at law
    constructor
    · nlinarith only [law,sqBound x b hx hb,sq_pos_of_pos (dist_pos.mpr na)]
    · nlinarith only [law,sqBound x a hx ha,sq_pos_of_pos (dist_pos.mpr nb)]
  have Xa : longitudinal a b a = 0 := by simp [longitudinal]
  have Xb : longitudinal a b b = D^2 := by
    rw [←ab,Erdos132.DiameterArc.dist_sq_coords]
    unfold longitudinal
    ring
  have Ya : side a b a=0 := by simp [side]
  have Yb : side a b b=0 := by unfold side; ring
  have disk (x : Plane) (hx : x ∈ A) :
      (longitudinal a b x)^2+(side a b x)^2 ≤ (D^2)^2 ∧
      (longitudinal a b x-D^2)^2+(side a b x)^2 ≤ (D^2)^2 := by
    have l := pythagoras a b x a
    have r := pythagoras a b x b
    rw [Xa,Ya,sub_zero,sub_zero,ab] at l
    rw [Xb,Yb,sub_zero,ab] at r
    constructor
    · rw [l,pow_two (D^2)]
      exact mul_le_mul_of_nonneg_left (sqBound x a hx ha) (sq_nonneg D)
    · rw [r,pow_two (D^2)]
      exact mul_le_mul_of_nonneg_left (sqBound x b hx hb) (sq_nonneg D)
  obtain ⟨p0,pD⟩ := interior p hp pa pb
  obtain ⟨q0,qD⟩ := interior q hq qa qb
  obtain ⟨pA,pB⟩ := disk p hp
  obtain ⟨qA,qB⟩ := disk q hq
  have pair := pythagoras a b p q
  rw [ab,pq,←pow_two] at pair
  by_contra! together
  rcases mul_nonneg_iff.mp together with ⟨s,t⟩|⟨s,t⟩
  · exact (not_lt_of_ge pair.ge) (upper_half p0 pD q0 qD s t pA pB qA qB)
  · have bound := upper_half p0 pD q0 qD (neg_nonneg.mpr s) (neg_nonneg.mpr t)
      (by nlinarith only [pA]) (by nlinarith only [pB]) (by nlinarith only [qA]) (by nlinarith only [qB])
    nlinarith only [bound,pair]

/-- Every pair among the four matched diameters in the thirteen-site
seven-length critical case strictly separates the endpoints of the other. -/
theorem critical {A : Finset Plane} (size : A.card=13) (levels : (spectrum A).card=7)
    (few : (rareDistances A).card ≤ 2)
    (noTen : ¬∃ B ⊆ A, B.card=10 ∧ (spectrum B).card ≤ 6) :
    ∃ D : ℝ, 0 < D ∧ pairMultiplicity A D=4 ∧ ∃ g : (Fin 4 × Bool) ↪ Plane,
      (∀ e, g e∈A) ∧ (∀ i, dist (g (i,false)) (g (i,true))=D) ∧
      ∀ i j : Fin 4, i≠j →
        side (g (i,false)) (g (i,true)) (g (j,false)) *
          side (g (i,false)) (g (i,true)) (g (j,true)) < 0 := by
  obtain ⟨D,_,pos,_,_,mD,_,_,_,upper,_,g,inside,pairs,_,_⟩ :=
    Erdos132.ThirteenDiameterMatching.critical_exposed size levels few noTen
  have opposite (i : Fin 4) : dist (g (i,false)) (g (i,true))=D := pairs (i,false)
  refine ⟨D,pos,mD,g,inside,opposite,?_⟩
  intro i j distinct
  have ne (a b : Bool) : g (j,a) ≠ g (i,b) := fun eq => distinct (congrArg Prod.fst (g.injective eq)).symm
  exact separate (inside _) (inside _) (inside _) (inside _) (opposite i) (opposite j)
    (ne _ _) (ne _ _) (ne _ _) (ne _ _) upper

end Erdos132.DiameterMatchingCrossings
#print axioms Erdos132.DiameterMatchingCrossings.separate
#print axioms Erdos132.DiameterMatchingCrossings.critical
