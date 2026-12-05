/- The diameter-star result for three or more neighbors is recorded in
https://erdosproblems.ai/wiki/research/erdos_132/star_diameter (September 2026).
The normalized chart proof below shows directly that a middle diameter
neighbor has no edge of the second length. Append after LongerPairStar.lean
and the canonical InnerTwoRed coordinates. -/

namespace Erdos132.DiameterStar

open Finset Erdos132.RankOneInner Erdos132.ExtremeLayerSupport
open Erdos132.InnerTwoRed (P Q R radius from_pin chart R_one)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open OMA.R_erdos_132_R2 (exists_sandwich_of_three_on_circle
  dist_pos_of_mem_image multiplicity_pos)
open scoped Classical

/-- Both lengths occur, d is smaller than D, and every length above d is D. -/
structure SecondDistance (A : Finset Plane) (d D : ℝ) : Prop where
  realized : d ∈ A.offDiag.image (fun p => dist p.1 p.2)
  diameter_realized : D ∈ A.offDiag.image (fun p => dist p.1 p.2)
  lt : d < D
  larger : ∀ x ∈ A, ∀ y ∈ A, d < dist x y → dist x y = D

private theorem farther_flank {p q u t : ℝ} (unit : u^2+t^2=1)
    (nonzero : t≠0) (rightward : 0<p) (opposite : q*t≤0) :
    (p-1)^2+q^2 < (p-u)^2+(q-t)^2 := by
  have below : u<1 := by
    nlinarith only [unit,sq_pos_of_ne_zero nonzero,sq_nonneg (u-1)]
  nlinarith only [unit,mul_pos rightward (sub_pos.mpr below),opposite]

/-- A point strictly nearer to the middle than the radius must be farther
from at least one of the two opposite flanks. All three pins have radius D. -/
theorem nearer_middle {a b x z w : Plane} {D : ℝ} (hD : 0<D)
    (xb : dist x a=D) (bb : dist b a=D) (zb : dist z a=D)
    (left : Erdos132.InnerThreeOuter.Y a b x < 0)
    (right : 0 < Erdos132.InnerThreeOuter.Y a b z)
    (near : dist w b<D) : dist w b<dist w x ∨ dist w b<dist w z := by
  let p := P a b w D
  let q := Q a b w D
  have small : R D w b<1 := by
    have ratio : dist w b/D<1 := (div_lt_iff₀ hD).2 (by simpa only [one_mul] using near)
    have squared := (sq_lt_sq₀ (div_nonneg dist_nonneg hD.le) (by norm_num : (0:ℝ)≤1)).2 ratio
    simpa only [R,one_pow] using squared
  have pin : (p-1)^2+q^2=R D w b := from_pin hD bb
  have pos : 0<p := by nlinarith only [pin,small,sq_nonneg p,sq_nonneg q]
  have lx : Q a b x D<0 := div_neg_of_neg_of_pos left (sq_pos_of_pos hD)
  have rz : 0<Q a b z D := div_pos right (sq_pos_of_pos hD)
  have step (j : Plane) (rad : dist j a=D) (nonzero : Q a b j D≠0)
      (opposite : q*Q a b j D≤0) : dist w b<dist w j := by
    have unit := (radius (z:=j) hD bb).trans (R_one hD rad)
    have far := farther_flank unit nonzero pos opposite
    have geom : (p-P a b j D)^2+(q-Q a b j D)^2=R D w j := chart hD bb w j
    have normalized : R D w b < R D w j := pin.symm.trans_lt (far.trans_eq geom)
    by_contra! close
    have ratio := div_le_div_of_nonneg_right close hD.le
    have squares := pow_le_pow_left₀ (div_nonneg (dist_nonneg : 0≤dist w j) hD.le) ratio 2
    exact (not_lt_of_ge squares) normalized
  by_cases sign : 0≤q
  · exact Or.inl (step x xb lx.ne (mul_nonpos_of_nonneg_of_nonpos sign lx.le))
  · exact Or.inr (step z zb rz.ne' (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge sign) rz.le))

/-- Any three neighbors at radius D>d around a hub of all longer pairs
contain a neighbor with no incident d-edge. No second-rank assumption is needed. -/
theorem exists_inactive {A : Finset Plane} {a : Plane} {d D : ℝ} (hd : 0<d) (lt : d<D)
    (hub : LongerStar A d a) (three : 3≤(neighbors A D a).card) :
    ∃ b ∈ neighbors A D a, neighbors A d b=∅ := by
  have hD := hd.trans lt
  have atD : ∀ x ∈ neighbors A D a, dist x a=D := fun _ h => (mem_filter.mp h).2
  obtain ⟨x,hx,b,hb,z,hz,left,right⟩ := exists_sandwich_of_three_on_circle
    hD (neighbors A D a) three atD
  refine ⟨b,hb,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro w hw
  obtain ⟨ws,wb⟩ := mem_filter.mp hw
  have cap (j : Plane) (hj : j ∈ neighbors A D a) : dist w j≤d := by
    by_contra! long
    rcases hub w ws j (mem_filter.mp hj).1 long with wa|ja
    · have h := atD b hb
      rw [wa,dist_comm a b,h] at wb
      linarith
    · have h := atD j hj
      rw [ja,dist_self] at h
      linarith
  rcases nearer_middle hD (atD x hx) (atD b hb) (atD z hz) left right
      (wb.trans_lt lt) with far|far
  · exact (not_lt_of_ge (cap x hx)) (wb.symm.trans_lt far)
  · exact (not_lt_of_ge (cap z hz)) (wb.symm.trans_lt far)

/-- If all diameter pairs contain a and a has at least three diameter neighbors,
the second-largest distance has at most as many pairs as there are sites. -/
theorem second_multiplicity_le {A : Finset Plane} {a : Plane} {d D : ℝ}
    (second : SecondDistance A d D)
    (star : ∀ x ∈ A, ∀ y ∈ A, dist x y=D → x=a ∨ y=a)
    (three : 3≤(neighbors A D a).card) : pairMultiplicity A d≤A.card := by
  have hd := dist_pos_of_mem_image second.realized
  have hub : LongerStar A d a := fun x xs y ys long =>
    star x xs y ys (second.larger x xs y ys long)
  obtain ⟨b,hb,empty⟩ := exists_inactive hd second.lt hub three
  have bs : b∈A := (mem_filter.mp hb).1
  have inactive (w : Plane) (ws : w∈A) : dist w b≠d := by
    intro wb
    have member : w ∈ neighbors A d b := mem_filter.mpr ⟨ws,wb⟩
    rw [empty] at member
    simpa using member
  have supp : Supports A (A.erase b) d := by
    intro x xs y ys xy
    refine ⟨mem_erase.mpr ⟨?_,xs⟩,mem_erase.mpr ⟨?_,ys⟩⟩
    · intro eq
      exact inactive y ys (by simpa only [eq,dist_comm b y] using xy)
    · intro eq
      exact inactive x xs (by simpa only [eq] using xy)
  have sub : A.erase b ⊆ A := fun _ h => (mem_erase.mp h).2
  have bound := support_le_add_one_of_longer_star (A:=A) (T:=A.erase b) hd hub sub supp
  have card : (A.erase b).card=A.card-1 := card_erase_of_mem bs
  have nonempty : 0<A.card := card_pos.mpr ⟨b,bs⟩
  omega

theorem second_rare {A : Finset Plane} {a : Plane} {d D : ℝ}
    (second : SecondDistance A d D)
    (star : ∀ x ∈ A, ∀ y ∈ A, dist x y=D → x=a ∨ y=a)
    (three : 3≤(neighbors A D a).card) : d ∈ rareDistances A :=
  mem_filter.mpr ⟨second.realized,multiplicity_pos second.realized,
    second_multiplicity_le second star three⟩

end Erdos132.DiameterStar

#print axioms Erdos132.DiameterStar.nearer_middle
#print axioms Erdos132.DiameterStar.exists_inactive
#print axioms Erdos132.DiameterStar.second_multiplicity_le
#print axioms Erdos132.DiameterStar.second_rare
