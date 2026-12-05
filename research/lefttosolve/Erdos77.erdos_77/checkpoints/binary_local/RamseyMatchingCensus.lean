prelude
import RamseyCliqueFamily

namespace Erdos77Matched

open Erdos77Binary (Cube total total_one total_mono)
open Erdos77BinarySwitch (sum_add sum_scale)
open Erdos77SwitchRigidity (sum_const)
open Erdos77ExtensionRows (Mask size)
open Erdos77Face (fixedCell)
open Erdos77CycleGap (bit)
open Erdos77CliqueIndependence (monoHit monoFamily)

/-- Vertices are enumerated in blocks of size one or two. Every
two-vertex block is a matched pair of opposite vertex colors. -/
inductive Matching where
  | empty
  | single (rest : Matching)
  | pair (rest : Matching)

def blocks : Matching → Nat
  | .empty => 0
  | .single R | .pair R => blocks R+1

def vertices : Matching → Nat
  | .empty => 0
  | .single R => vertices R+1
  | .pair R => vertices R+2

def coloring : (R : Matching) → Cube (blocks R) → Cube (vertices R)
  | .empty,_ => ()
  | .single R,(b,x) => (b,coloring R x)
  | .pair R,(b,x) => (!b,(b,coloring R x))

def transversal : Matching → Mask → Bool
  | .empty,_ => true
  | .single R,e => transversal R e
  | .pair R,e => !(e (vertices R) && e (vertices R+1)) && transversal R e

def transversalCount (R : Matching) : List Mask → Int
  | [] => 0
  | e::tail => bit (transversal R e)+transversalCount R tail

private theorem bits (b c : Bool) : bit (b && c)=bit b*bit c := by cases b <;> cases c <;> decide

private theorem children (n : Nat) (test : Bool → Bool) (f : Cube n → Bool) :
    total (n+1) (fun z => bit (test z.1 && f z.2))=
      (bit (test false)+bit (test true))*total n (fun x => bit (f x)) := by
  change total n (fun x => bit (test false && f x))+total n (fun x => bit (test true && f x))=_
  simp only [bits,sum_scale,Int.add_mul]

private theorem compose (n d u : Nat) (a b p t z : Int)
    (child : (2:Int)^d*z=t*2^n) (step : (2:Int)^u*(a+b)=2*p) :
    (2:Int)^(d+u)*((a+b)*z)=(p*t)*2^(n+1) := by
  rw [Int.pow_add,Int.pow_succ]
  calc
    _ = (2^u*(a+b))*(2^d*z) := by simp only [Int.mul_assoc,Int.mul_left_comm]
    _ = _ := by rw [step,child]; simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

private def ok (on color actual : Bool) : Bool := !on || (actual==color)
private def inc (b : Bool) : Nat := if b then 1 else 0

private theorem single_step (s c : Bool) :
    (2:Int)^(inc s)*(bit (ok s c false)+bit (ok s c true))=2*1 := by
  cases s <;> cases c <;> decide

private theorem pair_step (s t c : Bool) :
    (2:Int)^(inc s+inc t)*
      (bit (ok t c true && ok s c false)+bit (ok t c false && ok s c true))=2*bit (!(s && t)) := by
  cases s <;> cases t <;> cases c <;> decide

/-- Exact mass with denominators cleared. A paired edge entirely inside
the support kills the event. Every transversal support has the usual
independent fair probability to take a specified common color. -/
theorem matching_cell_mass (R : Matching) (e : Mask) (c : Bool) :
    (2:Int)^(size (vertices R) e)*total (blocks R) (fun x => bit (fixedCell (vertices R) e c (coloring R x)))=
      bit (transversal R e)*2^(blocks R) := by
  induction R with
  | empty => rfl
  | single R ih =>
    let z:=fun x : Cube (blocks R) => fixedCell (vertices R) e c (coloring R x)
    change (2:Int)^(size (vertices R) e+inc (e (vertices R)))*
      total (blocks R+1) (fun x => bit (ok (e (vertices R)) c x.1 && z x.2))=_
    rw [children]
    simpa only [Int.one_mul,transversal,blocks,z] using compose (blocks R) (size (vertices R) e) (inc (e (vertices R))) _ _ 1 _ _
      ih (single_step (e (vertices R)) c)
  | pair R ih =>
    let u:=e (vertices R)
    let v:=e (vertices R+1)
    let z:=fun x : Cube (blocks R) => fixedCell (vertices R) e c (coloring R x)
    let test:=fun b : Bool => ok v c (!b) && ok u c b
    have assoc (x : Cube (blocks R+1)) :
        bit (ok v c (!x.1) && (ok u c x.1 && z x.2))=bit (test x.1 && z x.2) := by
      rw [←Bool.and_assoc]
    change (2:Int)^(size (vertices R) e+inc u+inc v)*
      total (blocks R+1) (fun x => bit (ok v c (!x.1) && (ok u c x.1 && z x.2)))=
      bit (!(u && v) && transversal R e)*2^(blocks R+1)
    rw [funext assoc,children,bits (!(u && v)) (transversal R e),Nat.add_assoc]
    exact compose (blocks R) (size (vertices R) e) (inc u+inc v) _ _ _ _ _ ih (pair_step u v c)

theorem matching_family_mass (R : Matching) (r : Nat) (F : List Mask)
    (uniform : ∀e∈F,size (vertices R) e=r) :
    (2:Int)^r*total (blocks R) (fun x => monoFamily (vertices R) F (coloring R x))=
      transversalCount R F*(2*(2:Int)^(blocks R)) := by
  induction F with
  | nil => simp [monoFamily,transversalCount,sum_const]
  | cons e es ih =>
    have l:=matching_cell_mass R e true
    have h:=matching_cell_mass R e false
    rw [uniform e (List.Mem.head _)] at l h
    have tail:=ih (fun t ht => uniform t (List.mem_cons_of_mem _ ht))
    simp only [monoFamily,monoHit,transversalCount,sum_add,Int.mul_add,l,h,tail,Int.add_mul]
    have dup (a b : Int) : a*(2*b)=a*b+a*b := by rw [show 2*b=b+b by omega,Int.mul_add]
    simp only [dup]

private theorem pow_pos (n : Nat) : 0<(2:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

/-- Every matching leaves exponentially many transversal uniform
witnesses in any family covering every binary vertex coloring. -/
theorem matching_avoids_many (R : Matching) (r : Nat) (F : List Mask)
    (uniform : ∀e∈F,size (vertices R) e=r+1)
    (cover : ∀x,1≤monoFamily (vertices R) F x) :
    (2:Int)^r≤transversalCount R F := by
  have m:=matching_family_mass R (r+1) F uniform
  have h:=total_mono (blocks R) (fun x => cover (coloring R x))
  rw [total_one] at h
  have scaled:=Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (pow_pos (r+1)))
  rw [m,Int.pow_succ] at scaled
  have align (a b : Int) : a*(2*b)=(a*2)*b := (Int.mul_assoc _ _ _).symm
  rw [align] at scaled
  apply Int.le_of_not_gt
  intro bad
  have diff:=Int.mul_neg_of_neg_of_pos
    (show transversalCount R F*2-(2:Int)^r*2<0 by omega) (pow_pos (blocks R))
  rw [Int.sub_mul] at diff
  omega

end Erdos77Matched

#print axioms Erdos77Matched.matching_cell_mass
#print axioms Erdos77Matched.matching_family_mass
#print axioms Erdos77Matched.matching_avoids_many
