prelude
import RamseyHadamardOrbit

namespace Erdos77HadamardSwitch

open Erdos77TripleEnergy (total total_add total_congr total_constant total_single)
open Erdos77PuncturedEnergy (energy_expansion)
open Erdos77InducedBias (sum_mono)
open Erdos77WelchCells (phase)

def gram (n : Nat) (a : Nat → Nat → Bool) (x y : Nat) : Int :=
  total n (fun k => phase (a k x)*phase (a k y))

def magnitude (x : Int) : Int := if x<0 then -x else x

/-- Total absolute off-diagonal Gram error, over ordered pairs of columns. -/
def defect (n : Nat) (a : Nat → Nat → Bool) : Int :=
  total n (fun x => total n (fun y => if x=y then 0 else magnitude (gram n a x y)))

theorem energy_lower (n : Nat) (a : Nat → Nat → Bool) (f : Nat → Bool) :
    (n:Int)*n-defect n a≤total n (fun i => score n a f i*score n a f i) := by
  let T (x y : Nat):=(phase (f x)*phase (f y))*gram n a x y
  let E (x y : Nat):=if x=y then 0 else magnitude (gram n a x y)
  have diag (x : Nat) : gram n a x x=(n:Int) := by
    have pt (i : Nat) : phase (a i x)*phase (a i x)=1 := by cases a i x <;> rfl
    unfold gram; rw [funext pt,total_constant,Int.mul_one]
  have pt (x y : Nat) : (if x=y then (n:Int) else 0)≤T x y+E x y := by
    by_cases eq : x=y
    · subst y
      unfold T E
      rw [if_pos rfl,diag,if_pos rfl]
      cases f x <;> simp [phase]
    · unfold T E magnitude
      rw [if_neg eq,if_neg eq]
      cases f x <;> cases f y <;> simp [phase] <;> split <;> omega
  have row (x : Nat) (hx : x<n) : (n:Int)≤total n (T x)+total n (E x) := by
    have le:=sum_mono (n:=n) (fun y _ => pt x y)
    rw [total_single,if_pos hx,total_add] at le
    exact le
  have all:=sum_mono (n:=n) row
  rw [total_constant,total_add] at all
  have energy:=energy_expansion n (fun i x => phase (a i x)) (fun x => phase (f x))
  change total n (fun i => score n a f i*score n a f i)=total n (fun x => total n (T x)) at energy
  change (n:Int)*n≤total n (fun x => total n (T x))+defect n a at all
  omega

/-- For every Boolean table, actual degree balance forces switch concentration
up to exactly the measured Gram defect. No orthogonality is assumed. -/
theorem switch_concentration_of_degrees (n z : Nat) (hz : z<n) (a : Nat → Nat → Bool) (f : Nat → Bool)
    (B : Int) (B0 : 0≤B) (degrees : ∀i, i<n → i≠z →
      let d:=degree n z a f false i-degree n z a f true i
      (-B≤d ∧ d≤B)) :
    ∃e : Bool, (n:Int)*(2*count n (mismatch a z f) e)≤((n:Int)-1)*((B+2)*(B+2))+defect n a := by
  apply concentration n z hz a f (B+2) (defect n a) (by omega) (energy_lower n a f)
  apply score_bounds n z hz a f B
  intro i hi ne
  rw [degree_is_signed n z a f i hi ne]
  exact degrees i hi ne

end Erdos77HadamardSwitch

#print axioms Erdos77HadamardSwitch.energy_lower
#print axioms Erdos77HadamardSwitch.switch_concentration_of_degrees
