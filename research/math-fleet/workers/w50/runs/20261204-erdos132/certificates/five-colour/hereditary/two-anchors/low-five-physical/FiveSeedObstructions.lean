import OddDiameterChords
import Mathlib.Tactic.NormNum
set_option linter.unusedSimpArgs false

namespace Erdos132.FiveSeedObstructions
open OddDiameterChords

def gram (o a b : Point) : ℝ := sq o a+sq o b-sq a b

def det3 (a b c d e f g h i : ℝ) : ℝ := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

set_option maxHeartbeats 0 in
theorem minor_zero (o a b c d e f : Point) :
    det3 (gram o a d) (gram o a e) (gram o a f)
         (gram o b d) (gram o b e) (gram o b f)
         (gram o c d) (gram o c e) (gram o c f) = 0 := by
  simp only [det3,gram,sq,q,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem sq_symm (a b : Point) : sq a b=sq b a := by
  simp only [sq,q,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem sq_self (a : Point) : sq a a=0 := by simp [sq,q]
set_option maxHeartbeats 0 in
theorem forbidden0 (p0 p1 p2 p3 p4 p5 : Point) (d0 d1 d2 d3 d4 : ℝ)
    (nz0 : d3≠0)
    (nz1 : d3≠d1)
    (nz2 : d4≠d2)
    (e01 : sq p0 p1=d1)
    (e02 : sq p0 p2=d1)
    (e03 : sq p0 p3=d2)
    (e04 : sq p0 p4=d3)
    (e05 : sq p0 p5=d4)
    (e12 : sq p1 p2=d2)
    (e13 : sq p1 p3=d3)
    (e14 : sq p1 p4=d4)
    (e15 : sq p1 p5=d1)
    (e23 : sq p2 p3=d4)
    (e24 : sq p2 p4=d0)
    (e25 : sq p2 p5=d3)
    (e34 : sq p3 p4=d1)
    (e35 : sq p3 p5=d0)
    (e45 : sq p4 p5=d2)
    : False := by
  have e10 : sq p1 p0=d1 := (sq_symm _ _).trans e01
  have e20 : sq p2 p0=d1 := (sq_symm _ _).trans e02
  have e30 : sq p3 p0=d2 := (sq_symm _ _).trans e03
  have e40 : sq p4 p0=d3 := (sq_symm _ _).trans e04
  have e50 : sq p5 p0=d4 := (sq_symm _ _).trans e05
  have e21 : sq p2 p1=d2 := (sq_symm _ _).trans e12
  have e31 : sq p3 p1=d3 := (sq_symm _ _).trans e13
  have e41 : sq p4 p1=d4 := (sq_symm _ _).trans e14
  have e51 : sq p5 p1=d1 := (sq_symm _ _).trans e15
  have e32 : sq p3 p2=d4 := (sq_symm _ _).trans e23
  have e42 : sq p4 p2=d0 := (sq_symm _ _).trans e24
  have e52 : sq p5 p2=d3 := (sq_symm _ _).trans e25
  have e43 : sq p4 p3=d1 := (sq_symm _ _).trans e34
  have e53 : sq p5 p3=d0 := (sq_symm _ _).trans e35
  have e54 : sq p5 p4=d2 := (sq_symm _ _).trans e45
  have m0 := minor_zero p0 p1 p2 p4 p1 p3 p5
  have m1 := minor_zero p0 p1 p2 p3 p1 p3 p4
  have m2 := minor_zero p0 p1 p2 p3 p1 p2 p5
  have m3 := minor_zero p0 p1 p2 p3 p1 p4 p5
  have m4 := minor_zero p0 p1 p2 p4 p1 p2 p5
  have m5 := minor_zero p0 p1 p2 p4 p1 p3 p4
  have m6 := minor_zero p0 p1 p2 p5 p1 p3 p5
  have m7 := minor_zero p0 p1 p2 p5 p1 p4 p5
  have m8 := minor_zero p0 p1 p2 p4 p2 p3 p5
  have m9 := minor_zero p0 p1 p3 p4 p1 p4 p5
  have m10 := minor_zero p0 p1 p2 p5 p3 p4 p5
  have m11 := minor_zero p0 p1 p3 p4 p1 p3 p5
  have m12 := minor_zero p0 p1 p3 p4 p2 p3 p5
  have m13 := minor_zero p0 p1 p3 p4 p2 p4 p5
  have m14 := minor_zero p0 p1 p2 p3 p2 p4 p5
  simp only [gram,det3,sq_self,e01,e10,e02,e20,e03,e30,e04,e40,e05,e50,e12,e21,e13,e31,e14,e41,e15,e51,e23,e32,e24,e42,e25,e52,e34,e43,e35,e53,e45,e54] at m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14
  have identity : (6:ℝ)*(d3)*(d3-d1)*(d4-d2)=0 := by
    linear_combination - 4 * m0  - 1 * m1  - 3 * m2  + 4 * m3  + 5 * m4  + 5 * m5  - 3 * m6  + 1 * m7  + 2 * m8  + 3 * m9  + 2 * m10  - 3 * m11  - 2 * m12  - 2 * m13  - 2 * m14
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (6:ℝ)≠0) nz0) (sub_ne_zero.mpr nz1)) (sub_ne_zero.mpr nz2)) identity

set_option maxHeartbeats 0 in
theorem forbidden1 (p0 p1 p2 p3 p4 p5 : Point) (d0 d1 d2 d3 d4 : ℝ)
    (nz0 : d1≠0)
    (nz1 : d1≠d0)
    (nz2 : d3≠d2)
    (e01 : sq p0 p1=d1)
    (e02 : sq p0 p2=d0)
    (e03 : sq p0 p3=d2)
    (e04 : sq p0 p4=d1)
    (e05 : sq p0 p5=d2)
    (e12 : sq p1 p2=d3)
    (e13 : sq p1 p3=d0)
    (e14 : sq p1 p4=d1)
    (e15 : sq p1 p5=d3)
    (e23 : sq p2 p3=d4)
    (e24 : sq p2 p4=d2)
    (e25 : sq p2 p5=d3)
    (e34 : sq p3 p4=d3)
    (e35 : sq p3 p5=d2)
    (e45 : sq p4 p5=d4)
    : False := by
  have e10 : sq p1 p0=d1 := (sq_symm _ _).trans e01
  have e20 : sq p2 p0=d0 := (sq_symm _ _).trans e02
  have e30 : sq p3 p0=d2 := (sq_symm _ _).trans e03
  have e40 : sq p4 p0=d1 := (sq_symm _ _).trans e04
  have e50 : sq p5 p0=d2 := (sq_symm _ _).trans e05
  have e21 : sq p2 p1=d3 := (sq_symm _ _).trans e12
  have e31 : sq p3 p1=d0 := (sq_symm _ _).trans e13
  have e41 : sq p4 p1=d1 := (sq_symm _ _).trans e14
  have e51 : sq p5 p1=d3 := (sq_symm _ _).trans e15
  have e32 : sq p3 p2=d4 := (sq_symm _ _).trans e23
  have e42 : sq p4 p2=d2 := (sq_symm _ _).trans e24
  have e52 : sq p5 p2=d3 := (sq_symm _ _).trans e25
  have e43 : sq p4 p3=d3 := (sq_symm _ _).trans e34
  have e53 : sq p5 p3=d2 := (sq_symm _ _).trans e35
  have e54 : sq p5 p4=d4 := (sq_symm _ _).trans e45
  have m0 := minor_zero p0 p1 p2 p3 p1 p2 p4
  have m1 := minor_zero p0 p1 p2 p3 p1 p3 p4
  have m2 := minor_zero p0 p1 p2 p3 p1 p4 p5
  have m3 := minor_zero p0 p1 p2 p4 p1 p4 p5
  have m4 := minor_zero p0 p1 p3 p4 p1 p4 p5
  simp only [gram,det3,sq_self,e01,e10,e02,e20,e03,e30,e04,e40,e05,e50,e12,e21,e13,e31,e14,e41,e15,e51,e23,e32,e24,e42,e25,e52,e34,e43,e35,e53,e45,e54] at m0 m1 m2 m3 m4
  have identity : (6:ℝ)*(d1)*(d1-d0)*(d3-d2)=0 := by
    linear_combination 1 * m0  + 1 * m1  + 1 * m2  + 1 * m3  - 1 * m4
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (6:ℝ)≠0) nz0) (sub_ne_zero.mpr nz1)) (sub_ne_zero.mpr nz2)) identity

set_option maxHeartbeats 0 in
theorem forbidden2 (p0 p1 p2 p3 p4 p5 p6 : Point) (d0 d1 d2 d3 d4 : ℝ)
    (nz0 : d1≠d0)
    (nz1 : d2≠d1)
    (nz2 : d4≠d0)
    (e01 : sq p0 p1=d0)
    (e02 : sq p0 p2=d0)
    (e03 : sq p0 p3=d0)
    (e04 : sq p0 p4=d1)
    (e05 : sq p0 p5=d1)
    (e06 : sq p0 p6=d1)
    (e12 : sq p1 p2=d1)
    (e13 : sq p1 p3=d2)
    (e14 : sq p1 p4=d0)
    (e15 : sq p1 p5=d1)
    (e16 : sq p1 p6=d2)
    (e23 : sq p2 p3=d3)
    (e24 : sq p2 p4=d2)
    (e25 : sq p2 p5=d4)
    (e26 : sq p2 p6=d0)
    (e34 : sq p3 p4=d1)
    (e35 : sq p3 p5=d0)
    (e36 : sq p3 p6=d4)
    (e45 : sq p4 p5=d4)
    (e46 : sq p4 p6=d0)
    (e56 : sq p5 p6=d3)
    : False := by
  have e10 : sq p1 p0=d0 := (sq_symm _ _).trans e01
  have e20 : sq p2 p0=d0 := (sq_symm _ _).trans e02
  have e30 : sq p3 p0=d0 := (sq_symm _ _).trans e03
  have e40 : sq p4 p0=d1 := (sq_symm _ _).trans e04
  have e50 : sq p5 p0=d1 := (sq_symm _ _).trans e05
  have e60 : sq p6 p0=d1 := (sq_symm _ _).trans e06
  have e21 : sq p2 p1=d1 := (sq_symm _ _).trans e12
  have e31 : sq p3 p1=d2 := (sq_symm _ _).trans e13
  have e41 : sq p4 p1=d0 := (sq_symm _ _).trans e14
  have e51 : sq p5 p1=d1 := (sq_symm _ _).trans e15
  have e61 : sq p6 p1=d2 := (sq_symm _ _).trans e16
  have e32 : sq p3 p2=d3 := (sq_symm _ _).trans e23
  have e42 : sq p4 p2=d2 := (sq_symm _ _).trans e24
  have e52 : sq p5 p2=d4 := (sq_symm _ _).trans e25
  have e62 : sq p6 p2=d0 := (sq_symm _ _).trans e26
  have e43 : sq p4 p3=d1 := (sq_symm _ _).trans e34
  have e53 : sq p5 p3=d0 := (sq_symm _ _).trans e35
  have e63 : sq p6 p3=d4 := (sq_symm _ _).trans e36
  have e54 : sq p5 p4=d4 := (sq_symm _ _).trans e45
  have e64 : sq p6 p4=d0 := (sq_symm _ _).trans e46
  have e65 : sq p6 p5=d3 := (sq_symm _ _).trans e56
  have m0 := minor_zero p0 p1 p2 p3 p1 p2 p5
  have m1 := minor_zero p0 p1 p2 p3 p1 p3 p6
  have m2 := minor_zero p0 p1 p2 p3 p1 p4 p5
  have m3 := minor_zero p0 p1 p2 p3 p3 p4 p5
  have m4 := minor_zero p0 p1 p2 p3 p2 p4 p6
  have m5 := minor_zero p0 p1 p2 p4 p1 p2 p4
  have m6 := minor_zero p0 p1 p2 p4 p1 p2 p6
  have m7 := minor_zero p0 p1 p2 p4 p1 p3 p5
  have m8 := minor_zero p0 p1 p2 p4 p1 p3 p6
  have m9 := minor_zero p0 p1 p2 p4 p1 p5 p6
  have m10 := minor_zero p0 p1 p3 p4 p1 p3 p4
  have m11 := minor_zero p0 p1 p3 p4 p1 p3 p5
  have m12 := minor_zero p0 p1 p2 p3 p1 p3 p5
  simp only [gram,det3,sq_self,e01,e10,e02,e20,e03,e30,e04,e40,e05,e50,e06,e60,e12,e21,e13,e31,e14,e41,e15,e51,e16,e61,e23,e32,e24,e42,e25,e52,e26,e62,e34,e43,e35,e53,e36,e63,e45,e54,e46,e64,e56,e65] at m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12
  have identity : (3:ℝ)*(d1-d0)*(d2-d1)*(d4-d0)=0 := by
    linear_combination - 2 * m0  - 1 * m1  + 1 * m2  + 1 * m3  + 1 * m4  + 1 * m5  + 1 * m6  - 1 * m7  - 1 * m8  - 2 * m9  - 1 * m10  + 1 * m11  + 1 * m12
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (3:ℝ)≠0) (sub_ne_zero.mpr nz0)) (sub_ne_zero.mpr nz1)) (sub_ne_zero.mpr nz2)) identity

/-- Encoded words store the source's lexicographic upper triangle, five hues, low digit first. -/
def hue (n w : Nat) (i j : Fin n) : Fin 5 :=
  let a := min i.val j.val
  let b := max i.val j.val
  Fin.ofNat 5 ((w / 5^(a*(2*n-a-1)/2+b-a-1))%5)

def Realized (n w : Nat) : Prop := ∃ p : Fin n → Point, ∃ d : Fin 5 → ℝ,
  (∀ h, 0<d h) ∧ Function.Injective d ∧ ∀ i j, i≠j → sq (p i) (p j)=d (hue n w i j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem extra0 : ¬Realized 9 6011346555894559883570150 := by
  rintro ⟨p,d,pos,inj,matchEdges⟩
  apply forbidden0 (p 2) (p 4) (p 0) (p 8) (p 6) (p 7) (d 2) (d 0) (d 1) (d 3) (d 4)
  · exact ne_of_gt (pos 3)
  · exact fun eq => (by decide : (3:Fin 5)≠0) (inj eq)
  · exact fun eq => (by decide : (4:Fin 5)≠1) (inj eq)
  · have label : hue 9 6011346555894559883570150 2 4 = 0 := by decide +kernel
    exact (matchEdges 2 4 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 2 0 = 0 := by decide +kernel
    exact (matchEdges 2 0 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 2 8 = 1 := by decide +kernel
    exact (matchEdges 2 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 2 6 = 3 := by decide +kernel
    exact (matchEdges 2 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 2 7 = 4 := by decide +kernel
    exact (matchEdges 2 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 4 0 = 1 := by decide +kernel
    exact (matchEdges 4 0 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 4 8 = 3 := by decide +kernel
    exact (matchEdges 4 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 4 6 = 4 := by decide +kernel
    exact (matchEdges 4 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 4 7 = 0 := by decide +kernel
    exact (matchEdges 4 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 0 8 = 4 := by decide +kernel
    exact (matchEdges 0 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 0 6 = 2 := by decide +kernel
    exact (matchEdges 0 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 0 7 = 3 := by decide +kernel
    exact (matchEdges 0 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 8 6 = 0 := by decide +kernel
    exact (matchEdges 8 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 8 7 = 2 := by decide +kernel
    exact (matchEdges 8 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 6011346555894559883570150 6 7 = 1 := by decide +kernel
    exact (matchEdges 6 7 (by decide)).trans (congrArg d label)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem extra1 : ¬Realized 9 13238140412869342354084400 := by
  rintro ⟨p,d,pos,inj,matchEdges⟩
  apply forbidden1 (p 0) (p 3) (p 5) (p 6) (p 7) (p 8) (d 0) (d 1) (d 2) (d 3) (d 4)
  · exact ne_of_gt (pos 1)
  · exact fun eq => (by decide : (1:Fin 5)≠0) (inj eq)
  · exact fun eq => (by decide : (3:Fin 5)≠2) (inj eq)
  · have label : hue 9 13238140412869342354084400 0 3 = 1 := by decide +kernel
    exact (matchEdges 0 3 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 0 5 = 0 := by decide +kernel
    exact (matchEdges 0 5 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 0 6 = 2 := by decide +kernel
    exact (matchEdges 0 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 0 7 = 1 := by decide +kernel
    exact (matchEdges 0 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 0 8 = 2 := by decide +kernel
    exact (matchEdges 0 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 3 5 = 3 := by decide +kernel
    exact (matchEdges 3 5 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 3 6 = 0 := by decide +kernel
    exact (matchEdges 3 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 3 7 = 1 := by decide +kernel
    exact (matchEdges 3 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 3 8 = 3 := by decide +kernel
    exact (matchEdges 3 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 5 6 = 4 := by decide +kernel
    exact (matchEdges 5 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 5 7 = 2 := by decide +kernel
    exact (matchEdges 5 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 5 8 = 3 := by decide +kernel
    exact (matchEdges 5 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 6 7 = 3 := by decide +kernel
    exact (matchEdges 6 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 6 8 = 2 := by decide +kernel
    exact (matchEdges 6 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 13238140412869342354084400 7 8 = 4 := by decide +kernel
    exact (matchEdges 7 8 (by decide)).trans (congrArg d label)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem extra2 : ¬Realized 9 13685472503952828857595125 := by
  rintro ⟨p,d,pos,inj,matchEdges⟩
  apply forbidden1 (p 0) (p 4) (p 6) (p 5) (p 7) (p 8) (d 0) (d 1) (d 2) (d 3) (d 4)
  · exact ne_of_gt (pos 1)
  · exact fun eq => (by decide : (1:Fin 5)≠0) (inj eq)
  · exact fun eq => (by decide : (3:Fin 5)≠2) (inj eq)
  · have label : hue 9 13685472503952828857595125 0 4 = 1 := by decide +kernel
    exact (matchEdges 0 4 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 0 6 = 0 := by decide +kernel
    exact (matchEdges 0 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 0 5 = 2 := by decide +kernel
    exact (matchEdges 0 5 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 0 7 = 1 := by decide +kernel
    exact (matchEdges 0 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 0 8 = 2 := by decide +kernel
    exact (matchEdges 0 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 4 6 = 3 := by decide +kernel
    exact (matchEdges 4 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 4 5 = 0 := by decide +kernel
    exact (matchEdges 4 5 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 4 7 = 1 := by decide +kernel
    exact (matchEdges 4 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 4 8 = 3 := by decide +kernel
    exact (matchEdges 4 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 6 5 = 4 := by decide +kernel
    exact (matchEdges 6 5 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 6 7 = 2 := by decide +kernel
    exact (matchEdges 6 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 6 8 = 3 := by decide +kernel
    exact (matchEdges 6 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 5 7 = 3 := by decide +kernel
    exact (matchEdges 5 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 5 8 = 2 := by decide +kernel
    exact (matchEdges 5 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 13685472503952828857595125 7 8 = 4 := by decide +kernel
    exact (matchEdges 7 8 (by decide)).trans (congrArg d label)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem extra3 : ¬Realized 9 10466417257141431203235750 := by
  rintro ⟨p,d,pos,inj,matchEdges⟩
  apply forbidden1 (p 0) (p 3) (p 8) (p 5) (p 6) (p 7) (d 1) (d 0) (d 2) (d 3) (d 4)
  · exact ne_of_gt (pos 0)
  · exact fun eq => (by decide : (0:Fin 5)≠1) (inj eq)
  · exact fun eq => (by decide : (3:Fin 5)≠2) (inj eq)
  · have label : hue 9 10466417257141431203235750 0 3 = 0 := by decide +kernel
    exact (matchEdges 0 3 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 0 8 = 1 := by decide +kernel
    exact (matchEdges 0 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 0 5 = 2 := by decide +kernel
    exact (matchEdges 0 5 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 0 6 = 0 := by decide +kernel
    exact (matchEdges 0 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 0 7 = 2 := by decide +kernel
    exact (matchEdges 0 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 3 8 = 3 := by decide +kernel
    exact (matchEdges 3 8 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 3 5 = 1 := by decide +kernel
    exact (matchEdges 3 5 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 3 6 = 0 := by decide +kernel
    exact (matchEdges 3 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 3 7 = 3 := by decide +kernel
    exact (matchEdges 3 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 8 5 = 4 := by decide +kernel
    exact (matchEdges 8 5 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 8 6 = 2 := by decide +kernel
    exact (matchEdges 8 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 8 7 = 3 := by decide +kernel
    exact (matchEdges 8 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 5 6 = 3 := by decide +kernel
    exact (matchEdges 5 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 5 7 = 2 := by decide +kernel
    exact (matchEdges 5 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 10466417257141431203235750 6 7 = 4 := by decide +kernel
    exact (matchEdges 6 7 (by decide)).trans (congrArg d label)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem extra4 : ¬Realized 9 12064411583536190463378750 := by
  rintro ⟨p,d,pos,inj,matchEdges⟩
  apply forbidden2 (p 0) (p 1) (p 2) (p 3) (p 5) (p 6) (p 7) (d 0) (d 1) (d 2) (d 3) (d 4)
  · exact fun eq => (by decide : (1:Fin 5)≠0) (inj eq)
  · exact fun eq => (by decide : (2:Fin 5)≠1) (inj eq)
  · exact fun eq => (by decide : (4:Fin 5)≠0) (inj eq)
  · have label : hue 9 12064411583536190463378750 0 1 = 0 := by decide +kernel
    exact (matchEdges 0 1 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 0 2 = 0 := by decide +kernel
    exact (matchEdges 0 2 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 0 3 = 0 := by decide +kernel
    exact (matchEdges 0 3 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 0 5 = 1 := by decide +kernel
    exact (matchEdges 0 5 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 0 6 = 1 := by decide +kernel
    exact (matchEdges 0 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 0 7 = 1 := by decide +kernel
    exact (matchEdges 0 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 1 2 = 1 := by decide +kernel
    exact (matchEdges 1 2 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 1 3 = 2 := by decide +kernel
    exact (matchEdges 1 3 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 1 5 = 0 := by decide +kernel
    exact (matchEdges 1 5 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 1 6 = 1 := by decide +kernel
    exact (matchEdges 1 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 1 7 = 2 := by decide +kernel
    exact (matchEdges 1 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 2 3 = 3 := by decide +kernel
    exact (matchEdges 2 3 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 2 5 = 2 := by decide +kernel
    exact (matchEdges 2 5 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 2 6 = 4 := by decide +kernel
    exact (matchEdges 2 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 2 7 = 0 := by decide +kernel
    exact (matchEdges 2 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 3 5 = 1 := by decide +kernel
    exact (matchEdges 3 5 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 3 6 = 0 := by decide +kernel
    exact (matchEdges 3 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 3 7 = 4 := by decide +kernel
    exact (matchEdges 3 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 5 6 = 4 := by decide +kernel
    exact (matchEdges 5 6 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 5 7 = 0 := by decide +kernel
    exact (matchEdges 5 7 (by decide)).trans (congrArg d label)
  · have label : hue 9 12064411583536190463378750 6 7 = 3 := by decide +kernel
    exact (matchEdges 6 7 (by decide)).trans (congrArg d label)
end Erdos132.FiveSeedObstructions
#print axioms Erdos132.FiveSeedObstructions.minor_zero
#print axioms Erdos132.FiveSeedObstructions.forbidden0
#print axioms Erdos132.FiveSeedObstructions.forbidden1
#print axioms Erdos132.FiveSeedObstructions.forbidden2
#print axioms Erdos132.FiveSeedObstructions.extra0
#print axioms Erdos132.FiveSeedObstructions.extra1
#print axioms Erdos132.FiveSeedObstructions.extra2
#print axioms Erdos132.FiveSeedObstructions.extra3
#print axioms Erdos132.FiveSeedObstructions.extra4
