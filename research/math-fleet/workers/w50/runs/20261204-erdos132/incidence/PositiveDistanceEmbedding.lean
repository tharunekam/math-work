import HeronFrameTransport
import LorentzFromHeron
import PlanarGram

namespace Erdos132.PositiveDistanceEmbedding
open Finset
open Erdos132.HeronFrameAlgebra Erdos132.HeronFrameTransport
open Erdos132.CollinearRare (Plane)
open OMA.S_erdos_132 (pairMultiplicity)

private theorem congr_on {K : Type*} [Field K] {A : Finset Plane} (s t : Plane → Plane → K)
    (eq : ∀ i ∈ A, ∀ j ∈ A, s i j=t i j) {o b c x y : Plane}
    (ho : o∈A) (hb : b∈A) (hc : c∈A) (hx : x∈A) (hy : y∈A) :
    Equation s o b c x y ↔ Equation t o b c x y := by
  unfold Equation
  simp only [eq o ho b hb,eq o ho c hc,eq b hb c hc,eq o ho x hx,eq b hb x hx,
    eq c hc x hx,eq o ho y hy,eq b hb y hy,eq c hc y hy,eq x hx y hy]

/-- This statement uses Euclidean distances of genuine planar points, and
permits any positive common normalization of the squared distances. -/
theorem metric_frame (k : ℝ) (pos : 0<k) (o b c x y : Plane) :
    Equation (fun i j : Plane => k*(dist i j)^2) o b c x y := by
  let t := Real.sqrt k
  let v (i : Plane) : Vector ℝ := (t*(i 0-o 0),t*(i 1-o 1))
  have root : t^2=k := Real.sq_sqrt pos.le
  have zero : v o=(0,0) := by simp [v]
  have coords (i j : Plane) : squared (v i) (v j)=k*(dist i j)^2 := by
    change _=k*PlanarGram.sqDist i j
    rw [PlanarGram.sqDist_coords]
    calc
      _ = t^2*((i 0-j 0)^2+(i 1-j 1)^2) := by unfold squared; dsimp [v]; ring
      _ = _ := by rw [root]
  have exact_form := of_coordinates v o b c x y zero
  simpa only [coords] using exact_form

/-- The same metric identity holds after an arbitrary real embedding of
the normalized squared-distance field. -/
theorem transported_frame {K : Type*} [Field K] (i σ : K →+* ℝ)
    (A : Finset Plane) (s : Plane → Plane → K) (k : ℝ) (kpos : 0<k)
    (realizes : ∀ p ∈ A, ∀ q ∈ A, i (s p q)=k*(dist p q)^2)
    {o b c x y : Plane} (ho : o∈A) (hb : b∈A) (hc : c∈A) (hx : x∈A) (hy : y∈A) :
    Equation (fun a v => σ (s a v)) o b c x y := by
  apply (map_iff σ s o b c x y).2
  apply (map_iff i s o b c x y).1
  exact (congr_on _ _ realizes ho hb hc hx hy).2 (metric_frame k kpos o b c x y)

/-- Every embedding that keeps all off-diagonal squared lengths positive also
keeps all triangle Heron determinants nonnegative if a frequent length exists. -/
theorem heron_nonnegative {K : Type*} [Field K] (i σ : K →+* ℝ)
    (A : Finset Plane) (s : Plane → Plane → K) (k : ℝ) (kpos : 0<k)
    (realizes : ∀ p ∈ A, ∀ q ∈ A, i (s p q)=k*(dist p q)^2)
    (positive : ∀ p ∈ A, ∀ q ∈ A, p≠q → 0<σ (s p q))
    (o b c : Plane) (ho : o∈A) (hb : b∈A) (hc : c∈A) (ob : o≠b)
    (d : ℝ) (frequent : A.card<pairMultiplicity A d) :
    0≤heron (σ (s o b)) (σ (s o c)) (σ (s b c)) := by
  let t (u v : Plane) := σ (s u v)
  let D := t o b
  let H := heron D (t o c) (t b c)
  let X (v : Plane) := along D (t o v) (t b v)
  let Y (v : Plane) := transverse D (t o c) (t o v) (t c v) (X c) (X v)
  have identical (a : Plane) (ha : a∈A) (x : Plane) (hx : x∈A)
      (y : Plane) (hy : y∈A) (eq : dist a x=dist a y) : t a x=t a y := by
    apply congrArg σ
    apply i.injective
    rw [realizes a ha x hx,realizes a ha y hy,eq]
  have frame (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) :
      4*D*H*t x y=H*(X x-X y)^2+(Y x-Y y)^2 := by
    exact transported_frame i σ A s k kpos realizes ho hb hc hx hy
  exact LorentzFromHeron.nonnegative_of_frequent t D H X Y (positive o ho b hb ob)
    positive identical frame d frequent

/-- For a nonflat anchor triangle and one frequent actual length, the
conjugated distance table has a planar Euclidean realization up to a
single positive scale. The chart is explicit in the distance labels. -/
theorem conjugate_realization {K : Type*} [Field K] (i σ : K →+* ℝ)
    (A : Finset Plane) (s : Plane → Plane → K) (k : ℝ) (kpos : 0<k)
    (realizes : ∀ p ∈ A, ∀ q ∈ A, i (s p q)=k*(dist p q)^2)
    (positive : ∀ p ∈ A, ∀ q ∈ A, p≠q → 0<σ (s p q))
    (o b c : Plane) (ho : o∈A) (hb : b∈A) (hc : c∈A) (ob : o≠b)
    (nonflat : heron (σ (s o b)) (σ (s o c)) (σ (s b c))≠0)
    (d : ℝ) (frequent : A.card<pairMultiplicity A d) :
    ∃ scale : ℝ, 0<scale ∧ ∃ v : Plane → Vector ℝ, ∀ x ∈ A, ∀ y ∈ A,
      squared (v x) (v y)=scale*σ (s x y) := by
  let t (u v : Plane) := σ (s u v)
  let D := t o b
  let H := heron D (t o c) (t b c)
  let X (v : Plane) := along D (t o v) (t b v)
  let Y (v : Plane) := transverse D (t o c) (t o v) (t c v) (X c) (X v)
  have hp : 0<H := lt_of_le_of_ne (heron_nonnegative i σ A s k kpos realizes
    positive o b c ho hb hc ob d frequent) nonflat.symm
  have dp : 0<D := positive o ho b hb ob
  let r := Real.sqrt H
  have root : r^2=H := Real.sq_sqrt hp.le
  refine ⟨4*D*H,mul_pos (mul_pos (by norm_num) dp) hp,fun v => (r*X v,Y v),?_⟩
  intro x hx y hy
  have frame : 4*D*H*t x y=H*(X x-X y)^2+(Y x-Y y)^2 :=
    transported_frame i σ A s k kpos realizes ho hb hc hx hy
  calc
    _ = r^2*(X x-X y)^2+(Y x-Y y)^2 := by unfold squared; dsimp; ring
    _ = _ := by rw [root]; exact frame.symm

end Erdos132.PositiveDistanceEmbedding

#print axioms Erdos132.PositiveDistanceEmbedding.metric_frame
#print axioms Erdos132.PositiveDistanceEmbedding.heron_nonnegative

#print axioms Erdos132.PositiveDistanceEmbedding.transported_frame
#print axioms Erdos132.PositiveDistanceEmbedding.conjugate_realization
