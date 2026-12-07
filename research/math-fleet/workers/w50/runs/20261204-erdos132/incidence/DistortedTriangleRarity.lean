import PositiveDistanceEmbedding

namespace Erdos132.DistortedTriangleRarity
open Finset
open Erdos132.HeronFrameAlgebra Erdos132.HeronFrameTransport Erdos132.PositiveDistanceEmbedding
open Erdos132.CollinearRare (Plane)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- A single positive real embedding that makes one Heron determinant
negative forces every actual length to be rare. One extremal site already
determines at least n−1 distinct actual lengths. -/
theorem all_rare {K : Type*} [Field K] (i σ : K →+* ℝ)
    (A : Finset Plane) (s : Plane → Plane → K) (k : ℝ) (kpos : 0<k)
    (realizes : ∀ p ∈ A, ∀ q ∈ A, i (s p q)=k*(dist p q)^2)
    (positive : ∀ p ∈ A, ∀ q ∈ A, p≠q → 0<σ (s p q))
    (o b c : Plane) (ho : o∈A) (hb : b∈A) (hc : c∈A) (ob : o≠b)
    (negative : heron (σ (s o b)) (σ (s o c)) (σ (s b c))<0) :
    rareDistances A=A.offDiag.image (fun e => dist e.1 e.2) ∧
    A.card-1≤(rareDistances A).card := by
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
      4*D*H*t x y=H*(X x-X y)^2+(Y x-Y y)^2 :=
    transported_frame i σ A s k kpos realizes ho hb hc hx hy
  let M := LorentzFromHeron.model t D H X Y (positive o ho b hb ob) negative positive identical frame
  exact ⟨M.all_rare,M.pred_card_le_rare⟩

/-- An elementary sufficient test for a negative conjugated determinant.
The inputs are squared lengths, so this uses no square roots. -/
theorem stretched {a b c : ℝ} (pa : 0<a) (pb : 0<b) (huge : 2*(a+b)<c) :
    heron a b c<0 := by
  have sum : 0<a+b := add_pos pa pb
  have one : a+b<c-a-b := by linarith
  have prod := mul_pos (sub_pos.mpr one) (show 0<(c-a-b)+(a+b) by linarith)
  unfold heron along
  nlinarith only [prod,sq_nonneg (a-b)]

end Erdos132.DistortedTriangleRarity

#print axioms Erdos132.DistortedTriangleRarity.all_rare
#print axioms Erdos132.DistortedTriangleRarity.stretched
