import AbsoluteStar
import MirrorSectors

/-! Exact weighted trace certificates. The trace of ζ^k equals a signed sum
of q over full q-cycles dividing k. The 60th-power case uses a fourfold
positive weight and the seven final mirror cases use a single factor. -/

namespace Erdos132.WeightedTrace

open Erdos132.AbsoluteStar
open Erdos132.MirrorSectors

def units (n : Nat) : List Nat := (List.range n).filter (fun a => Nat.gcd n a == 1)

def cycle (n q : Nat) : List Nat := (List.range q).map (fun k => n/q*k)

def positiveCycles : Nat → List Nat
  | 12 => [12,2]
  | 18 => [18,3]
  | 24 => [24,4]
  | 30 => [30,5,3,2]
  | 42 => [42,7,3,2]
  | 60 => [60,10,6,4]
  | _ => []

def negativeCycles : Nat → List Nat
  | 12 => [6,4]
  | 18 => [9,6]
  | 24 => [12,8]
  | 30 => [15,10,6,1]
  | 42 => [21,14,6,1]
  | 60 => [30,20,12,2]
  | _ => []

def trace (n : Nat) (k : Int) : Int :=
  let f (q : Nat) := if k % (q:Int)=0 then (q:Int) else 0
  ((positiveCycles n).map f).sum - ((negativeCycles n).map f).sum

def weighted : Nat → Nat → Int → Int → Int
  | 0,n,_,k => trace n k
  | t+1,n,v,k => 2*weighted t n v k + weighted t n v (k+v) + weighted t n v (k-v)

def bank (h : Nat) : List Int := match h with
  | 1 => [1012,784,366,160,214,336,398,416,474,560,506,224,-108,-256,-184,0,184,256,108,-224,-506,-560,-474,-416,-398,-336,-214,-160,-366,-784,-1012,-784,-366,-160,-214,-336,-398,-416,-474,-560,-506,-224,108,256,184,0,-184,-256,-108,224,506,560,474,416,398,336,214,160,366,784]
  | 7 => [1012,416,-184,-560,-366,-336,108,224,214,160,506,256,-398,-784,-474,0,474,784,398,-256,-506,-160,-214,-224,-108,336,366,560,184,-416,-1012,-416,184,560,366,336,-108,-224,-214,-160,-506,-256,398,784,474,0,-474,-784,-398,256,506,160,214,224,108,-336,-366,-560,-184,416]
  | 11 => [1012,224,-474,-160,184,336,398,256,-366,-560,506,784,-108,-416,-214,0,214,416,108,-784,-506,560,366,-256,-398,-336,-184,160,474,-224,-1012,-224,474,160,-184,-336,-398,-256,366,560,-506,-784,108,416,214,0,-214,-416,-108,784,506,-560,-366,256,398,336,184,-160,-474,224]
  | 13 => [1012,-256,-214,-560,474,336,108,-784,184,160,506,-416,-398,224,366,0,-366,-224,398,416,-506,-160,-184,784,-108,-336,-474,560,214,256,-1012,256,214,560,-474,-336,-108,784,-184,-160,-506,416,398,-224,-366,0,366,224,-398,-416,506,160,184,-784,108,336,474,-560,-214,-256]
  | 17 => [1012,256,-214,560,474,-336,108,784,184,-160,506,416,-398,-224,366,0,-366,224,398,-416,-506,160,-184,-784,-108,336,-474,-560,214,-256,-1012,-256,214,-560,-474,336,-108,-784,-184,160,-506,-416,398,224,-366,0,366,-224,-398,416,506,-160,184,784,108,-336,474,560,-214,256]
  | 19 => [1012,-224,-474,160,184,-336,398,-256,-366,560,506,-784,-108,416,-214,0,214,-416,108,784,-506,-560,366,256,-398,336,-184,-160,474,224,-1012,224,474,-160,-184,336,-398,256,366,-560,-506,784,108,-416,214,0,-214,416,-108,-784,506,560,-366,-256,398,-336,184,160,-474,-224]
  | 23 => [1012,-416,-184,560,-366,336,108,-224,214,-160,506,-256,-398,784,-474,0,474,-784,398,256,-506,160,-214,224,-108,-336,366,-560,184,416,-1012,416,184,-560,366,-336,-108,224,-214,160,-506,256,398,-784,474,0,-474,784,-398,-256,506,-160,214,-224,108,336,-366,560,-184,-416]
  | 29 => [1012,-784,366,-160,214,-336,398,-416,474,-560,506,-224,-108,256,-184,0,184,-256,108,224,-506,560,-474,416,-398,336,-214,160,-366,784,-1012,784,-366,160,-214,336,-398,416,-474,560,-506,224,108,-256,184,0,-184,256,-108,-224,506,-560,474,-416,398,-336,214,-160,366,-784]
  | _ => []

def inverse (n h : Nat) : Nat := ((List.range n).find? (fun j => (h*j)%n==1)).getD 0

def stored (h : Nat) (k : Int) : Int := (bank h).getD ((k%60).toNat) 0

def shape (w : List Int) (f : Int → Int) : Int :=
  (w.map (fun u => (w.map (fun v => f (u-v))).sum)).sum

def starGap (row : AbsoluteStar.Row) (code : Nat) : Int :=
  let h := code/64
  let P := AbsoluteStar.sites row
  let chosen := AbsoluteStar.displacement P ((code/8)%8) (code%8)
  let forced := AbsoluteStar.displacement P 5 (if row.q1>0 then 3 else 1)
  shape chosen (stored h) - shape forced (stored h)

def mirrorGap (w : Witness) : Int :=
  let P := MirrorSectors.sites w.n w.a
  let other := (pair P w.n w.i w.j).map Int.ofNat
  let diam := (pair P w.n 4 2).map Int.ofNat
  let T := weighted 1 w.n (inverse w.n w.h : Int)
  shape other T - shape diam T

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- The signed cycles are a literal equality of multisets of exponents. -/
theorem cycles_complete : ∀ n ∈ ([12,18,24,30,42,60] : List Nat),
    ((units n) ++ (negativeCycles n).flatMap (cycle n)).Perm
      ((positiveCycles n).flatMap (cycle n)) := by
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with h|h|h|h|h|h <;> subst n <;> decide +kernel

theorem correct_bank : ([1,7,11,13,17,19,23,29] : List Nat).all (fun h =>
    (List.range 60).all (fun k => stored h k == weighted 4 60 (inverse 60 h : Int) k)) = true := by
  decide +kernel

theorem every_strict_star :
    (AbsoluteStar.census.zip AbsoluteStar.certificates).all
      (fun rw => decide (20 ≤ starGap rw.1 rw.2)) = true := by decide +kernel

theorem all_seven_mirrors : witnesses.map mirrorGap = [40,36,60,48,74,14,6] := by decide +kernel

#print axioms cycles_complete
#print axioms correct_bank
#print axioms every_strict_star
#print axioms all_seven_mirrors

end Erdos132.WeightedTrace
