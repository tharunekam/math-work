import Lean
open Lean Grind

namespace MO460505.Incidence

theorem no_odd_residual (w j b c : Int) (hw : w=2*j+1)
    (h₁ : 13*w-143=2*b+4*c) (h₂ : w*(w-1)=6*b+20*c) : False := by
  have hiz : 4*(j^2-6*j-b-4*c)+130=0 := by
    calc
      _ = (w*(w-1) - (13*w-143))-(4*b+16*c) := by rw [hw] <;> grind
      _ = 0 := by rw [h₁,h₂] <;> omega
  omega

theorem residual_histogram (a b c w j : Int)
    (h₀ : a+b+c=143) (h₁ : a+3*b+5*c=13*w)
    (hp : w*(w-1)=6*b+20*c) (hw : w=2*j+1) : False := by
  exact no_odd_residual w j b c hw (by omega) hp

theorem pencil_multipliers :
    (13:Nat)*10+3=133 ∧ 143-13=130 ∧
    6*5*143=66*65 ∧ 5*12=60 ∧ 130=2*60+10 ∧
    133*143=1463*13 ∧ 133*66=2926*3 := by decide

def histOK (a b c d e : Nat) : Bool :=
  let m := [a,b,c,d,e]
  (List.range 4).all fun i =>
    let x := i+1
    m.getD x 0 == 0 ||
      (m.getD ((3*x)%5) 0 + 1 == m.getD x 0 && m.getD (5-x) 0 == a)

def checkAt (a b c d : Nat) : Bool :=
  let e := 13-(a+b+c+d)
  !(histOK a b c d e) || a==13

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem local_five_histograms :
    (List.range 14).all (fun a =>
      (List.range (14-a)).all (fun b =>
        (List.range (14-a-b)).all (fun c =>
          (List.range (14-a-b-c)).all (fun d => checkAt a b c d))))=true := by decide

def gaussian : Nat → Int × Int
  | 0 => (1,0)
  | n+1 =>
    let (a,b) := gaussian n
    (a-b,a+b)

set_option maxRecDepth 1500 in
theorem minus_type_sum : (gaussian 133).1= -(2^66 : Int) := by decide

end MO460505.Incidence

#print axioms MO460505.Incidence.residual_histogram
#print axioms MO460505.Incidence.pencil_multipliers
#print axioms MO460505.Incidence.local_five_histograms
#print axioms MO460505.Incidence.minus_type_sum
