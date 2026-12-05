prelude
import RamseyCliqueIndependence
import RamseyPropertyBCensus

namespace Erdos77CliqueIndependence

open Erdos77Binary (Cube total total_one)
open Erdos77BinarySwitch (sum_add sum_scale)
open Erdos77SwitchRigidity (sum_const)
open Erdos77ExtensionRows (Table Mask size Monochrome)
open Erdos77PropertyB (hits hits_total)

/-- Number of monochromatic members of F, summing both colors of the
vertex coloring. Edges of positive order are counted at most once. -/
def monoFamily (n : Nat) (F : List Mask) (x : Cube n) : Int :=
  match F with
  | [] => 0
  | e::tail => monoHit n e x+monoFamily n tail x

theorem monoFamily_hits (n : Nat) (F : List Mask) (x : Cube n) :
    monoFamily n F x=hits n true F x+hits n false F x := by
  induction F with
  | nil => rfl
  | cons e es ih => simp only [monoFamily,monoHit,hits,ih]; omega

private theorem row_total (n : Nat) (e : Mask) (H : List Mask) (C K : Int)
    (pairs : ∀f∈H,C*total n (fun x => monoHit n e x*monoHit n f x)=K) :
    C*total n (fun x => monoHit n e x*monoFamily n H x)=(H.length:Int)*K := by
  induction H with
  | nil => simp [monoFamily,sum_const]
  | cons f fs ih =>
    have first:=pairs f (List.Mem.head _)
    have tail:=ih (fun g hg => pairs g (List.mem_cons_of_mem f hg))
    simp only [monoFamily,Int.mul_add,sum_add,first,tail,List.length_cons,
      Int.natCast_add,Int.cast_ofNat_Int,Int.add_mul,Int.one_mul]
    omega

private theorem family_total (n : Nat) (F H : List Mask) (C K : Int)
    (pairs : ∀e∈F,∀f∈H,C*total n (fun x => monoHit n e x*monoHit n f x)=K) :
    C*total n (fun x => monoFamily n F x*monoFamily n H x)=(F.length:Int)*((H.length:Int)*K) := by
  induction F with
  | nil => simp [monoFamily,sum_const]
  | cons e es ih =>
    have first:=row_total n e H C K (pairs e (List.Mem.head _))
    have tail:=ih (fun g hg => pairs g (List.mem_cons_of_mem e hg))
    simp only [monoFamily,Int.add_mul,sum_add,Int.mul_add,first,tail,List.length_cons,
      Int.natCast_add,Int.cast_ofNat_Int,Int.one_mul]
    omega

/-- Fair vertex coloring gives the literal joint first moment of the
two actual opposite-colored uniform clique families. No assumptions on
whether the graph has Ramsey-critical order are needed. -/
theorem fair_family_count (n r s : Nat) (G : Table) (F H : List Mask)
    (red : ∀e∈F,size n e=r ∧ Monochrome n G true e)
    (blue : ∀f∈H,size n f=s ∧ Monochrome n G false f) :
    (2:Int)^(r+s)*total n (fun x => monoFamily n F x*monoFamily n H x)=
      (F.length:Int)*((H.length:Int)*(4*(2:Int)^n)) := by
  apply family_total
  intro e he f hf
  obtain ⟨er,em⟩:=red e he
  obtain ⟨fs,fm⟩:=blue f hf
  simpa only [er,fs] using fair_pair_independent n G e f em fm

theorem monoFamily_total (n r : Nat) (F : List Mask) (uniform : ∀e∈F,size n e=r) (le : r≤n) :
    (2:Int)^r*total n (monoFamily n F)=2*((F.length:Int)*(2:Int)^n) := by
  have eq : monoFamily n F=(fun x => hits n true F x+hits n false F x) := funext (monoFamily_hits n F)
  rw [eq,sum_add,hits_total n r true F uniform,hits_total n r false F uniform]
  have norm : (2:Int)^r*((F.length:Int)*2^(n-r))=(F.length:Int)*2^n := by
    rw [Int.mul_left_comm,←Int.pow_add,show r+(n-r)=n by omega]
  rw [Int.mul_add,norm]
  omega

end Erdos77CliqueIndependence

#print axioms Erdos77CliqueIndependence.monoFamily_hits
#print axioms Erdos77CliqueIndependence.fair_family_count
#print axioms Erdos77CliqueIndependence.monoFamily_total
