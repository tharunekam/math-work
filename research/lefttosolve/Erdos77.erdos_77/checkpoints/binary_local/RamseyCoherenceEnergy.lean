prelude
import RamseyHadamardDefect

namespace Erdos77HadamardSwitch

open Erdos77TripleEnergy (total total_add total_scale total_congr total_constant total_single correlation product_totals)
open Erdos77PuncturedEnergy (energy_expansion)
open Erdos77InducedBias (sum_mono)
open Erdos77WelchCells (phase)

/-- Lower frame bound for signals on t columns, using only pair coherence D.
The diagonal contributes n·t and at most t(t−1) cross terms can cancel. -/
theorem support_energy (n : Nat) (a : Nat → Nat → Bool) (D : Int)
    (coh : ∀x, x<n → ∀y, y<n → x≠y → -D≤gram n a x y ∧ gram n a x y≤D)
    (h v : Nat → Int) (supp : ∀x, x<n → (h x=0 ∧ v x=0) ∨ (h x=1 ∧ (v x=1 ∨ v x= -1))) :
    let t:=total n h
    let u:=correlation n (fun i x => phase (a i x)) v
    ((n:Int)+D)*t≤total n (fun i => u i*u i)+D*(t*t) := by
  let T (x y : Nat):=(v x*v y)*gram n a x y
  have diag (x : Nat) : gram n a x x=(n:Int) := by
    have pt (i : Nat) : phase (a i x)*phase (a i x)=1 := by cases a i x <;> rfl
    unfold gram; rw [funext pt,total_constant,Int.mul_one]
  have pt (x : Nat) (hx : x<n) (y : Nat) (hy : y<n) :
      (if x=y then ((n:Int)+D)*h x else 0)≤T x y+D*(h x*h y) := by
    by_cases eq : x=y
    · subst y
      unfold T; rw [if_pos rfl,diag]
      rcases supp x hx with ⟨r,s⟩|⟨r,s|s⟩ <;> rw [r,s] <;> simp
    · rw [if_neg eq]
      unfold T
      have G:=coh x hx y hy eq
      rcases supp x hx with ⟨r,s⟩|⟨r,s|s⟩ <;> rcases supp y hy with ⟨t,w⟩|⟨t,w|w⟩ <;>
        rw [r,s,t,w] <;> simp <;> omega
  have row (x : Nat) (hx : x<n) :
      ((n:Int)+D)*h x≤total n (T x)+D*total n (fun y => h x*h y) := by
    have le:=sum_mono (n:=n) (pt x hx)
    rw [total_single,if_pos hx,total_add,total_scale] at le
    exact le
  have all:=sum_mono (n:=n) row
  rw [total_scale,total_add,total_scale,←product_totals] at all
  have E:=energy_expansion n (fun i x => phase (a i x)) v
  change _=total n (fun x => total n (T x)) at E
  rw [←E] at all
  exact all

end Erdos77HadamardSwitch

#print axioms Erdos77HadamardSwitch.support_energy
