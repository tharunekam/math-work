import SevenLatticeRadii
import Mathlib.Tactic

namespace Erdos132.OneNewLatticeLength
open Erdos132.PlanarGram (Plane sqDist gramPolynomial gram_eq_zero)
open Erdos132.SevenLatticeRadii (palette heron finite_check)

structure Quadratic where
  a : ℤ
  b : ℤ
  c : ℤ

def eval (p : Quadratic) (q : ℝ) : ℝ := p.a*q^2+p.b*q+p.c

def resultant (p t : Quadratic) : ℤ :=
  if p.a=0 ∧ t.a=0 then p.b*t.c-t.b*p.c
  else (p.a*t.c-t.a*p.c)^2-(p.a*t.b-t.a*p.b)*(p.b*t.c-t.b*p.c)

private theorem resultant_vanishes {p t : Quadratic} {q : ℝ}
    (hp : eval p q=0) (ht : eval t q=0) : resultant p t=0 := by
  rcases p with ⟨a,b,c⟩
  rcases t with ⟨d,e,f⟩
  simp only [eval] at hp ht
  simp only [resultant]
  split_ifs with h
  · rcases h with ⟨rfl,rfl⟩
    push_cast at hp ht
    have r : (b:ℝ)*f-e*c=0 := by
      linear_combination (b:ℝ)*ht-(e:ℝ)*hp
    exact_mod_cast r
  · let u : ℝ := (a:ℝ)*e-d*b
    let v : ℝ := (a:ℝ)*f-d*c
    let w : ℝ := (b:ℝ)*f-e*c
    have huv : u*q+v=0 := by
      dsimp [u,v]
      linear_combination (a:ℝ)*ht-(d:ℝ)*hp
    have huw : u*q^2-w=0 := by
      dsimp [u,w]
      linear_combination (e:ℝ)*hp-(b:ℝ)*ht
    have hw : w=u*q^2 := by linarith
    have hv : v= -(u*q) := by linarith
    have r : v^2-u*w=0 := by rw [hw,hv]; ring
    dsimp [u,v,w] at r
    exact_mod_cast r

def one (r a b : ℤ) : Quadratic :=
  if a=b then ⟨0,r,a^2-4*r*a⟩
  else ⟨r,a*b-2*r*(a+b),r*(a-b)^2⟩

def two (r a : ℤ) : Quadratic := ⟨1,-4*r,r*a⟩

def three (r : ℤ) : Quadratic := ⟨0,1,-3*r⟩

def factors (r : ℤ) : List Quadratic :=
  three r :: ((palette.map (two r)) ++
    palette.flatMap (fun a=>palette.map (one r a)))

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem integer_check :
    (factors 9).all (fun p=>(factors 12).all (fun t=>decide (resultant p t≠0)))=true := by
  decide

def admissible (q x : ℝ) : Prop := x=q ∨ ∃a∈palette,x=(a:ℝ)

def H (r a b c : ℝ) : ℝ :=
  r*(2*(a*b+b*c+c*a)-a^2-b^2-c^2)-a*b*c

private theorem one_factor {q : ℝ} (positive : 0<q) {r a b : ℤ}
    (ha : a∈palette) (hb : b∈palette) (h : H r q a b=0) :
    ∃p∈factors r,eval p q=0 := by
  refine ⟨one r a b,?_,?_⟩
  · apply List.mem_cons_of_mem
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
  · by_cases he : a=b
    · subst b
      have g : q*((r:ℝ)*q+((a:ℝ)^2-4*r*a))=0 := by
        dsimp [H] at h
        linear_combination -h
      simpa [one,eval] using (mul_eq_zero.mp g).resolve_left (ne_of_gt positive)
    · simp only [one,if_neg he,eval]
      push_cast
      dsimp [H] at h
      linear_combination -h

private theorem two_factor {q : ℝ} {r a : ℤ} (ha : a∈palette)
    (h : H r q q a=0) : ∃p∈factors r,eval p q=0 := by
  refine ⟨two r a,?_,?_⟩
  · apply List.mem_cons_of_mem
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  · have posInt : 0<a := by
      simp [Erdos132.SevenLatticeRadii.palette] at ha
      omega
    have pos : (0:ℝ)<a := by exact_mod_cast posInt
    have g : (a:ℝ)*(q^2-4*r*q+r*a)=0 := by
      dsimp [H] at h
      linear_combination -h
    have z := (mul_eq_zero.mp g).resolve_left (ne_of_gt pos)
    simp [two,eval]
    linear_combination z

private theorem three_factor {q : ℝ} (positive : 0<q) {r : ℤ}
    (h : H r q q q=0) : ∃p∈factors r,eval p q=0 := by
  refine ⟨three r,by simp [factors],?_⟩
  have g : q^2*(q-3*r)=0 := by
    dsimp [H] at h
    linear_combination -h
  have z := (mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (ne_of_gt positive))
  simp [three,eval]
  linear_combination z

private theorem factor_of_pin {q a b c : ℝ} {r : ℤ}
    (positive : 0<q) (choice : r∈([9,12]:List ℤ))
    (ha : admissible q a) (hb : admissible q b) (hc : admissible q c)
    (h : H r a b c=0) : ∃p∈factors r,eval p q=0 := by
  rcases ha with rfl|⟨u,hu,rfl⟩ <;>
    rcases hb with rfl|⟨v,hv,rfl⟩ <;>
    rcases hc with rfl|⟨w,hw,rfl⟩
  · exact three_factor positive h
  · exact two_factor hw h
  · apply two_factor hv
    dsimp [H] at *
    linear_combination h
  · exact one_factor positive hv hw h
  · apply two_factor hu
    dsimp [H] at *
    linear_combination h
  · apply one_factor positive hu hw
    dsimp [H] at *
    linear_combination h
  · apply one_factor positive hu hv
    dsimp [H] at *
    linear_combination h
  · have er:=List.all_eq_true.mp finite_check r choice
    have eu:=List.all_eq_true.mp er u hu
    have ev:=List.all_eq_true.mp eu v hv
    have neq:=of_decide_eq_true (List.all_eq_true.mp ev w hw)
    exfalso
    apply neq
    unfold heron
    dsimp [H] at h
    have eq:=sub_eq_zero.mp h
    exact_mod_cast eq

/-- An arbitrary center with three neighbors at the chosen squared radius.
Their three mutual squared distances must belong to the augmented palette. -/
def geometricPin (scale q : ℝ) (r : ℤ) : Prop :=
  ∃o x y z : Plane,∃a b c : ℝ,
    admissible q a ∧ admissible q b ∧ admissible q c ∧
    sqDist o x=scale*r ∧ sqDist o y=scale*r ∧ sqDist o z=scale*r ∧
    sqDist x y=scale*a ∧ sqDist x z=scale*b ∧ sqDist y z=scale*c

private theorem factor_of_geometry {scale q : ℝ} {r : ℤ}
    (scalePos : 0<scale) (positive : 0<q) (choice : r∈([9,12]:List ℤ))
    (pin : geometricPin scale q r) : ∃p∈factors r,eval p q=0 := by
  rcases pin with ⟨o,x,y,z,a,b,c,ha,hb,hc,ox,oy,oz,xy,xz,yz⟩
  apply factor_of_pin positive choice ha hb hc
  have g:=gram_eq_zero o x y z
  rw [ox,oy,oz,xy,xz,yz] at g
  unfold gramPolynomial at g
  have factor : 2*scale^3*H r a b c=0 := by
    dsimp [H]
    nlinarith only [g]
  exact (mul_eq_zero.mp factor).resolve_left (ne_of_gt (by positivity))

/-- Adjoining any single positive squared distance to the seven-square triangular
palette still forbids a three-spoke at square 9 or at square 12. The two centers
and all six neighbors are independent. -/
theorem no_pair_of_pins {scale q : ℝ} (scalePos : 0<scale) (positive : 0<q) :
    ¬(geometricPin scale q 9 ∧ geometricPin scale q 12) := by
  rintro ⟨pin9,pin12⟩
  obtain ⟨p,hp,zp⟩:=factor_of_geometry scalePos positive (by decide : (9:ℤ)∈[9,12]) pin9
  obtain ⟨t,ht,zt⟩:=factor_of_geometry scalePos positive (by decide : (12:ℤ)∈[9,12]) pin12
  have row:=List.all_eq_true.mp integer_check p hp
  exact (of_decide_eq_true (List.all_eq_true.mp row t ht)) (resultant_vanishes zp zt)

end Erdos132.OneNewLatticeLength
#print axioms Erdos132.OneNewLatticeLength.integer_check
#print axioms Erdos132.OneNewLatticeLength.no_pair_of_pins
