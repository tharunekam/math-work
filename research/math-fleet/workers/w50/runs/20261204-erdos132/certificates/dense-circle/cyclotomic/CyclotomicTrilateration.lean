import CyclotomicSplitModel
import SplitSpecialization
import SplitCircleCenter

namespace Erdos132.CyclotomicTrilateration

open Erdos132.SplitSpecialization Erdos132.CyclotomicSplitModel Erdos132.SplitCircle

variable {t : ℕ} {K L : Type*} [Field K] [Field L] [CharZero K]

def coordinates {R : Type*} [CommRing R] (u : Rˣ) : R × R :=
  ((u:R),(↑(u⁻¹):R))

def chordLabel {R : Type*} [CommRing R] (u : Rˣ) : R :=
  2-(u:R)-(↑(u⁻¹):R)

theorem map_label {R : Type*} [CommRing R] (f : R →+* L) (u : Rˣ) :
    f (chordLabel u) = chord (f (u:R)) := by
  simp [chordLabel,chord,map_unit_inverse]

theorem site_square {R : Type*} [CommRing R] (f : R →+* L) (q : L × L) (u : Rˣ) :
    distance q (site f (coordinates u)) = square q (f (u:R)) := by
  simp only [distance,site,coordinates,square,map_unit_inverse]

theorem den_nonzero {R : Type*} [CommRing R] (f : R →+* L)
    (u v w : Rˣ) (a b c : R)
    (vu : f (v:R) ≠ f (u:R)) (wu : f (w:R) ≠ f (u:R)) (vw : f (v:R) ≠ f (w:R)) :
    f (ofThree u v w a b c).den ≠ 0 := by
  rw [map_den]
  exact det_ne (u.isUnit.map f).ne_zero (v.isUnit.map f).ne_zero
    (w.isUnit.map f).ne_zero vu wu vw

/-- A simultaneous good-prime image of every measured old label and every
coincidence among the measured labels. No coefficient field for the original
unknown point and no lift of its unmeasured distances are assumed. -/
theorem simultaneous (ht : 0<t) {z : K} {g : L} (hz : IsPrimitiveRoot z t)
    (hg : IsPrimitiveRoot g t) (P : K × K) (u v w a b c : Fin t)
    (vu : v≠u) (wu : w≠u) (vw : v≠w)
    (ha : square P (z^u.val)=chord (z^a.val))
    (hb : square P (z^v.val)=chord (z^b.val))
    (hc : square P (z^w.val)=chord (z^c.val)) :
    ∃ Q : L × L,
      (∀ (s e : Fin t), square P (z^s.val)=chord (z^e.val) →
        square Q (g^s.val)=chord (g^e.val)) ∧
      (∀ (s r : Fin t), square P (z^s.val)=square P (z^r.val) →
        square Q (g^s.val)=square Q (g^r.val)) := by
  let i := specialize ht hz
  let j := specialize ht hg
  let U := vertex ht hz
  let C (e : Fin t) := chordLabel (U e)
  let A := ofThree (U u) (U v) (U w) (C a) (C b) (C c)
  have vi (k : Fin t) : i (U k : Coeff t)=z^k.val := map_vertex ht hz hz k
  have vj (k : Fin t) : j (U k : Coeff t)=g^k.val := map_vertex ht hz hg k
  have ci (k : Fin t) : i (C k)=chord (z^k.val) := (map_label i (U k)).trans (congrArg chord (vi k))
  have cj (k : Fin t) : j (C k)=chord (g^k.val) := (map_label j (U k)).trans (congrArg chord (vj k))
  have ii : Function.Injective (fun s : Fin t => i (U s : Coeff t)) := vertices_distinct ht hz hz
  have ij : Function.Injective (fun s : Fin t => j (U s : Coeff t)) := vertices_distinct ht hz hg
  have di : i A.den≠0 := den_nonzero i _ _ _ _ _ _ (ii.ne vu) (ii.ne wu) (ii.ne vw)
  have dj : j A.den≠0 := den_nonzero j _ _ _ _ _ _ (ij.ne vu) (ij.ne wu) (ij.ne vw)
  have reconstruction : P=point i A := by
    apply three_measurements i P (U u) (U v) (U w) (C a) (C b) (C c)
      (ii.ne vu) (ii.ne wu) (ii.ne vw)
    · simpa only [vi,ci] using ha
    · simpa only [vi,ci] using hb
    · simpa only [vi,ci] using hc
  refine ⟨point j A, ?_, ?_⟩
  · intro s e eqp
    rw [reconstruction] at eqp
    have old : distance (point i A) (site i (coordinates (U s)))=i (C e) := by
      simpa only [site_square,vi,ci] using eqp
    have H := transfer_value i j (faithful ht hz) A (coordinates (U s)) (C e) di dj old
    simpa only [site_square,vj,cj] using H
  · intro s r eqp
    rw [reconstruction] at eqp
    have old : distance (point i A) (site i (coordinates (U s)))=
        distance (point i A) (site i (coordinates (U r))) := by
      simpa only [site_square,vi] using eqp
    have H := transfer_equal i j (faithful ht hz) A (coordinates (U s)) (coordinates (U r)) di dj old
    simpa only [site_square,vj] using H

#print axioms Erdos132.CyclotomicTrilateration.den_nonzero
#print axioms Erdos132.CyclotomicTrilateration.simultaneous

end Erdos132.CyclotomicTrilateration
