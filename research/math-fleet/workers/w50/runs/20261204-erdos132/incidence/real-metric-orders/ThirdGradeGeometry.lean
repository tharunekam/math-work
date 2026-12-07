import ThirdGradeKernel
import PlanarGram

namespace Erdos132.ThirdGradeGeometry
open Erdos132.PlanarGram Erdos132.ThirdGradeKernel

/-- Twice the usual dot product and oriented area in a diameter frame.
No orientation, division or square root is needed in the coordinate map. -/
def horizontal (a b x : Plane) : ℝ :=
  2*((b 0-a 0)*(x 0-a 0)+(b 1-a 1)*(x 1-a 1))

def vertical (a b x : Plane) : ℝ :=
  2*((b 0-a 0)*(x 1-a 1)-(b 1-a 1)*(x 0-a 0))

theorem horizontal_eq (a b x : Plane) :
    horizontal a b x = sqDist x a-sqDist x b+sqDist a b := by
  simp only [horizontal,sqDist_coords]
  ring

theorem pair_identity (a b x y : Plane) :
    (horizontal a b x-horizontal a b y)^2+
    (vertical a b x-vertical a b y)^2 = 4*sqDist a b*sqDist x y := by
  simp only [horizontal,vertical,sqDist_coords]
  ring

theorem anchors (a b : Plane) :
    horizontal a b a=0 ∧ vertical a b a=0 ∧
    horizontal a b b=2*sqDist a b ∧ vertical a b b=0 := by
  simp only [horizontal,vertical,sqDist_coords]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

structure Encodes (p : Pin) (x y : ℝ) : Prop where
  xcoord : (p.horizontal:ℝ)=x
  signed_square : (p.radical:ℝ)=y*|y|

/-- The signed square exactly identifies a real ordinate. -/
private theorem signed_square_inj {u v : ℝ} (h : u*|u|=v*|v|) : u=v := by
  rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hu,abs_of_nonneg hv] at h
    nlinarith
  · rw [abs_of_nonneg hu,abs_of_nonpos hv] at h
    nlinarith [sq_nonneg u,sq_nonneg v]
  · rw [abs_of_nonpos hu,abs_of_nonneg hv] at h
    nlinarith [sq_nonneg u,sq_nonneg v]
  · rw [abs_of_nonpos hu,abs_of_nonpos hv] at h
    nlinarith

theorem identical {a b x y : Plane} (ab : a≠b) {p : Pin}
    (hx : Encodes p (horizontal a b x) (vertical a b x))
    (hy : Encodes p (horizontal a b y) (vertical a b y)) : x=y := by
  have eqx := hx.xcoord.symm.trans hy.xcoord
  have eqy := signed_square_inj (hx.signed_square.symm.trans hy.signed_square)
  have h := pair_identity a b x y
  rw [eqx,eqy,sub_self,sub_self] at h
  by_contra ne
  have p₁ := sqDist_pos ab
  have p₂ := sqDist_pos ne
  nlinarith [mul_pos p₁ p₂]

/-- Recover one entry of the exact pool from the two true squared
distances to the diameter anchors. -/
theorem candidate {a b x : Plane} {m d e : Nat}
    (hm : sqDist a b=m) (hd : sqDist x a=d) (he : sqDist x b=e)
    (allowed : List Nat) (dm : d∈allowed) (em : e∈allowed) :
    ∃ p∈candidates m allowed, Encodes p (horizontal a b x) (vertical a b x) := by
  let u : Int := (d:Int)-(e:Int)+m
  let r : Int := 4*(m:Int)*(d:Int)-u^2
  have hxu : (u:ℝ)=horizontal a b x := by
    rw [horizontal_eq,hd,he,hm]
    simp [u]
  have hy2 : (r:ℝ)=(vertical a b x)^2 := by
    have h := pair_identity a b x a
    obtain ⟨h0,h1,_,_⟩ := anchors a b
    rw [h0,h1,sub_zero,sub_zero,hm,hd,←hxu] at h
    dsimp [r]
    push_cast
    linarith
  have rn : 0 ≤ r := by
    have hr : (0:ℝ) ≤ r := hy2.trans_ge (sq_nonneg _)
    exact_mod_cast hr
  have inside (p : Pin) (hp : p∈(if r<0 then [] else if r=0 then [⟨u,0⟩]
        else [⟨u,r⟩,⟨u,-r⟩] : List Pin)) : p∈candidates m allowed := by
    unfold candidates
    exact List.mem_flatMap.mpr ⟨d,dm,List.mem_flatMap.mpr ⟨e,em,hp⟩⟩
  by_cases rz : r=0
  · have yz : vertical a b x=0 := by
      rw [rz] at hy2
      norm_num at hy2
      nlinarith
    exact ⟨⟨u,0⟩,inside _ (by simp [rz]),hxu,by simp [yz]⟩
  · by_cases sign : 0≤vertical a b x
    · refine ⟨⟨u,r⟩,inside _ (by simp [not_lt.mpr rn,rz]),hxu,?_⟩
      simpa [abs_of_nonneg sign, pow_two] using hy2
    · refine ⟨⟨u,-r⟩,inside _ (by simp [not_lt.mpr rn,rz]),hxu,?_⟩
      change ((-r:Int):ℝ)=_
      rw [Int.cast_neg,hy2,abs_of_nonpos (le_of_not_ge sign)]
      ring

theorem anchor_left (a b : Plane) :
    Encodes ⟨0,0⟩ (horizontal a b a) (vertical a b a) := by
  obtain ⟨hx,hy,_,_⟩ := anchors a b
  constructor <;> simp [hx,hy]

theorem anchor_right (a b : Plane) (m : Nat) (hm : sqDist a b=m) :
    Encodes ⟨2*(m:Int),0⟩ (horizontal a b b) (vertical a b b) := by
  obtain ⟨_,_,hx,hy⟩ := anchors a b
  constructor <;> simp [hx,hm,hy]

#print axioms pair_identity
#print axioms identical
#print axioms candidate
end Erdos132.ThirdGradeGeometry
