import CubicProjectors
import QuadraticRat

/-! Rational integral trace-square identity for integer matrices satisfying a cubic. -/
namespace Ramsey552.IntegerCubic
open Lean.Grind PivotTrace
variable {I F K : Type} [CommRing F] [CommRing K]

def lift (e : F→K) (A : Matrix I F) : Matrix I K := fun i j=>e (A i j)

private theorem lift_total (e : F→K) (e0 : e 0=0) (ad : ∀a b,e (a+b)=e a+e b)
    (t : List I) (f : I→F) : e (total t f)=total t (fun i=>e (f i)) := by
  induction t with
  | nil => exact e0
  | cons i t ih => simp only [total,ad,ih]

theorem lift_trace (e : F→K) (e0 : e 0=0) (ad : ∀a b,e (a+b)=e a+e b)
    (t : List I) (A : Matrix I F) : e (trace t A)=trace t (lift e A) :=
  lift_total e e0 ad t _

theorem lift_cubic (e : F→K) (e0 : e 0=0) (ad : ∀a b,e (a+b)=e a+e b)
    (pd : ∀a b,e (a*b)=e a*e b) (t : List I) (A : Matrix I F) (c : F)
    (cu : ∀i j,mul t A (mul t A A) i j=c*A i j) :
    ∀i j,mul t (lift e A) (mul t (lift e A) (lift e A)) i j=e c*(lift e A) i j := by
  have mult (B C : Matrix I F) : lift e (mul t B C)=mul t (lift e B) (lift e C) := by
    funext i j
    unfold lift mul
    rw [lift_total e e0 ad]
    exact congr t (fun u=>pd _ _)
  intro i j
  have eq:=congrArg e (cu i j)
  change (lift e (mul t A (mul t A A))) i j=e (c*A i j) at eq
  rwa [mult,mult,pd] at eq

theorem trace_square [DecidableEq I] (t : List I) (cover : ∀ i,i∈t) (A : Matrix I Int)
    (c : Int) (nz : c≠0) (cu : ∀i j,mul t A (mul t A A) i j=c*A i j) :
    ∃ z : Int,trace t A*trace t A=c*(z*z) := by
  let e : Int→Rat := fun v=>(v:Rat)
  let B:=lift e A
  let d:=e c
  have cd : d≠0 := fun eq=>nz (Rat.intCast_inj.mp (show (c:Rat)=((0:Int):Rat) from eq))
  have bcu:=lift_cubic e rfl Rat.intCast_add Rat.intCast_mul t A c cu
  have tr:=lift_trace e rfl Rat.intCast_add t A
  change e (trace t A)=trace t B at tr
  by_cases square : ∃r:Rat,r*r=d
  · obtain ⟨r,rs⟩:=square
    have denom : (2:Rat)*(r*r)≠0 := by rw [rs];grind
    have pol (i j : I) : mul t B (mul t B B) i j=r*r*B i j := by rw [rs];exact bcu i j
    obtain ⟨a,b,sign⟩:=CubicProjectors.signed (F:=Rat)
      (fun x ne=>⟨x⁻¹,Rat.mul_inv_cancel x ne⟩) t cover B r _ (Rat.mul_inv_cancel _ denom) pol
    refine ⟨(a:Int)-(b:Int),Rat.intCast_inj.mp ?_⟩
    simp only [Rat.intCast_mul,Rat.intCast_sub]
    change e (trace t A)*e (trace t A)=d*(((a:Rat)-(b:Rat))*((a:Rat)-(b:Rat)))
    rw [tr,sign,←rs]
    change (r*((a:Rat)-(b:Rat)))*(r*((a:Rat)-(b:Rat)))=r*r*_
    grind +ring
  · let v : Rat→QuadraticRat.Q d := QuadraticRat.val
    let C:=lift v B
    let r:=QuadraticRat.root d
    have rs : r*r=v d := QuadraticRat.root_sq d
    have cu' := lift_cubic v QuadraticRat.val_zero QuadraticRat.val_add QuadraticRat.val_mul
      t B d bcu
    have pol (i j : I) : mul t C (mul t C C) i j=r*r*C i j := by rw [rs];exact cu' i j
    have denom : (2:QuadraticRat.Q d)*(r*r)≠0 := by
      rw [rs]
      intro no
      have re := congrArg QuadraticRat.Q.re no
      change 2*d+d*0*0=0 at re
      grind +ring
    obtain ⟨w,inv⟩:=QuadraticRat.unit square _ denom
    obtain ⟨a,b,sign⟩:=CubicProjectors.signed (QuadraticRat.unit square) t cover C r w inv pol
    have trQ:=lift_trace v QuadraticRat.val_zero QuadraticRat.val_add t B
    change v (trace t B)=trace t C at trQ
    rw [←trQ] at sign
    have re:=congrArg QuadraticRat.Q.re sign
    have imag:=QuadraticRat.real_root_diff (D:=d) a b
    change trace t B=(r*((OfNat.ofNat a : QuadraticRat.Q d)-OfNat.ofNat b)).re at re
    have eq0 : e (trace t A)=0 := tr.trans (re.trans imag)
    have z : trace t A=0 := Rat.intCast_inj.mp (show e (trace t A)=e 0 from eq0)
    exact ⟨0,by rw [z];grind +ring⟩

#print axioms trace_square
end Ramsey552.IntegerCubic
