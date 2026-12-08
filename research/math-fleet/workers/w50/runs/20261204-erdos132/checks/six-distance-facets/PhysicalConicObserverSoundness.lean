import ConicObserverCalibration
import ConicObserverPolynomialSoundness
import PhysicalConicCoordinateSoundness

namespace Erdos132.ConicSpokes
open Erdos132.ConicGram (Family originalSite originalHue)
open Erdos132.ConicFrame (Diagram hue xrow yrow edge Modeled)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.RealRootCover (val val_scale val_mul val_agree)
open Erdos132.ReflectedPattern (digit)

def GoodPalette (C : Diagram) (t : ℝ) : Prop :=
  val t C.common≠0 ∧ (∀ k : Fin 5,val t (hue C k)≠0) ∧
    ∀ k l : Fin 5,k≠l → val t (hue C k)≠val t (hue C l)

def obeys (F : Family) (C : Diagram) (t z x y : ℝ) (labels : Nat → Nat) : Prop :=
  let i:=labels (originalSite F 0)
  let j:=labels (originalSite F 1)
  let k:=labels (originalSite F 2)
  let A:=anchor C i j k
  ¬(i=5 ∧ j=5 ∧ k=5) ∧ x=evalP t z A.xp ∧ y=evalP t z A.yp ∧
    val t A.c₀+val t A.c₁*z+val t A.c₂*z^2=0 ∧
    ∀ n,n<7 → evalP t z (line F C A n (labels n))=0

/-- All external observers share one parameter, one sixth squared radius and
one normalized coordinate system. Coordinate and spoke witnesses are computed
from actual points, so repeated sixth-color labels always refer to the same
physical distance. -/
def PhysicalObservers (F : Family) (C : Diagram) : Prop :=
  ∀ (p : Nat → Plane) (r : Nat → ℝ),
    (∀ k,k<6 → 0<r k) → (∀ k l,k<6 → l<6 → k≠l → r k≠r l) →
    (∀ k,k<5 → r k≤r 5) →
    (∀ i j,i<7 → j<7 → i≠j → sqDist (p i) (p j)=r (digit 7 F.sourceWord i j)) →
    ∃ (t s z : ℝ) (X Y : Nat → ℝ), 0<s ∧ s=r (originalHue F 0) ∧
      z=val t C.common*(r 5/s) ∧ GoodPalette C t ∧
      (∀ k,k<5 → val t (hue C k)=val t C.common*(r k/s)) ∧
      (∀ i,i<7 → val t (xrow C i)=X i ∧ val t (yrow C i)=Y i) ∧
      (∀ i j,normForm (X i-X j) (Y i-Y j)=9*(val t C.common)^2*(sqDist (p i) (p j)/s)) ∧
      ∀ b labels,(∀ n,n<7 → labels n<6) →
        (∀ n,n<7 → sqDist (p b) (p n)=r (labels n)) →
        obeys F C t z (X b) (Y b) labels

theorem physical_observers (F : Family) (C : Diagram) (models : Modeled F C)
    (rows : calibrated F C) (baseHue : originalHue F 0<5)
    (siteBound : ∀ h : Fin 3,originalSite F h<7) : PhysicalObservers F C := by
  intro p r pos distinct largest edges
  obtain ⟨t,s,U,V,sp,side,qn,lengths,pins,metric⟩:=
    models p r (fun _ k=>pos _ (by omega)) (fun _ _ k l ne=>distinct _ _ (by omega) (by omega) ne) edges
  let q:=val t C.common
  let z:=q*(r 5/s)
  let X:=fun i=>3*q*U i
  let Y:=fun i=>3*q*V i
  have sn : s≠0:=ne_of_gt sp
  have good : GoodPalette C t := by
    refine ⟨qn,?_,?_⟩
    · intro k
      rw [lengths k k.isLt]
      exact mul_ne_zero qn (div_ne_zero (ne_of_gt (pos k (by omega))) sn)
    · intro k l diff eq
      rw [lengths k k.isLt,lengths l l.isLt] at eq
      have a:=mul_left_cancel₀ qn eq
      have b : r k=r l := by
        have h:=congrArg (fun v : ℝ=>v*s) a
        simpa only [div_mul_cancel₀ _ sn] using h
      exact distinct k l (by omega) (by omega) (fun e=>diff (Fin.ext e)) b
  have scaled (i j : Nat) : normForm (X i-X j) (Y i-Y j)=9*q^2*(sqDist (p i) (p j)/s) := by
    unfold normForm
    dsimp only [X,Y]
    linear_combination (9*q^2)*(metric i j)
  refine ⟨t,s,z,X,Y,sp,side,rfl,good,lengths,pins,scaled,?_⟩
  intro b labels bound spoke
  let o:=originalSite F 0
  let e:=originalSite F 1
  let c:=originalSite F 2
  let A:=anchor C (labels o) (labels e) (labels c)
  have measured (n : Nat) (hn : n<7) :
      evalP t z (spokeRadius C (labels n))=q*(r (labels n)/s) := by
    by_cases isNew : labels n=5
    · simp [isNew,spokeRadius,evalP,val,z]
    · have hn' : labels n<5 := by have hh:=bound n hn; omega
      simp [spokeRadius,isNew,evalP,val,lengths _ hn',q]
  have spokeNorm (n : Nat) (hn : n<7) :
      normForm (X b-val t (xrow C n)) (Y b-val t (yrow C n))=
        9*q*evalP t z (spokeRadius C (labels n)) := by
    obtain ⟨px,py⟩:=pins n hn
    change val t (xrow C n)=X n at px
    change val t (yrow C n)=Y n at py
    rw [px,py,measured n hn]
    have h:=scaled b n
    rw [spoke n hn] at h
    linear_combination h
  obtain ⟨ox,oy,ex,ey,cx,cy,radius⟩:=rows
  have vx0 : val t (xrow C o)=0:=val_agree t _ _ ox
  have vy0 : val t (yrow C o)=0:=val_agree t _ _ oy
  have vxe : val t (xrow C e)=3*q := by simpa only [val_scale,Int.cast_ofNat] using val_agree t _ _ ex
  have vye : val t (yrow C e)=0:=val_agree t _ _ ey
  have vxc : val t (xrow C c)=0:=val_agree t _ _ cx
  have vyc : val t (yrow C c)=3*q := by simpa only [val_scale,Int.cast_ofNat] using val_agree t _ _ cy
  have atO:=spokeNorm o (siteBound 0)
  have atE:=spokeNorm e (siteBound 1)
  have atC:=spokeNorm c (siteBound 2)
  rw [vx0,vy0,sub_zero,sub_zero] at atO
  rw [vxe,vye,sub_zero] at atE
  rw [vxc,vyc,sub_zero] at atC
  obtain ⟨ox',oy'⟩:=observer_coordinates _ _ _ _ _ _ qn atO atE atC
  have hx : X b=evalP t z A.xp:=ox'.trans (eval_x C _ _ _ t z).symm
  have hy : Y b=evalP t z A.yp:=oy'.trans (eval_y C _ _ _ t z).symm
  refine ⟨?_,hx,hy,?_,?_⟩
  · rintro ⟨l₀,l₁,l₂⟩
    change labels o=5 at l₀
    change labels e=5 at l₁
    change labels c=5 at l₂
    rw [l₀,l₁,l₂] at ox' oy'
    rw [l₀] at atO
    simp only [spokeRadius,if_pos rfl,evalP,val,Int.cast_one,mul_zero,
      add_zero,one_mul,zero_add] at ox' oy' atO
    have xb : X b=q := by linarith only [ox']
    have yb : Y b=q := by linarith only [oy']
    rw [xb,yb] at atO
    unfold normForm at atO
    have eq : q*(q-3*z)=0 := by linear_combination atO/3
    have inner:=(mul_eq_zero.mp eq).resolve_left qn
    have ratioEq : r 5/s=1/3 := by
      apply (mul_left_cancel₀ qn : q*(r 5/s)=q*(1/3) → _)
      dsimp only [z] at inner
      linear_combination -inner/3
    have sh:=largest _ baseHue
    rw [←side] at sh
    have impossible : r 5=(1/3)*s:=(div_eq_iff sn).mp ratioEq
    linarith
  · apply eval_circle
    change normForm (evalP t z A.xp) (evalP t z A.yp)=9*q*evalP t z (spokeRadius C (labels o))
    rwa [←hx,←hy]
  · intro n hn
    have rad:=val_agree t _ _ (radius ⟨n,hn⟩)
    rw [val_qp,val_mul,val_scale,Int.cast_ofNat] at rad
    apply eval_line
    rw [←hx,←hy]
    exact observer_pin _ _ _ _ _ _ _ _ atO rad (spokeNorm n hn)

end Erdos132.ConicSpokes
#print axioms Erdos132.ConicSpokes.physical_observers
