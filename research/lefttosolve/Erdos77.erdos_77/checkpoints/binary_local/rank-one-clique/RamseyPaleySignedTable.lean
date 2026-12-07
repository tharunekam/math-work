prelude
import RamseySignedQuadratic
import RamseyPaleyBase

namespace Erdos77PaleyRankOne

open Erdos77TripleEnergy Erdos77SignedApproximation

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def graph (x y : Nat) : Bool := Erdos77PaleyBase.red (x%17) (y%17)

def sign (x y : Nat) : Int :=
  if x=y then 0 else if graph x y then 1 else -1

def conference (x y : Nat) : Int :=
  if x=17 then (if y=17 then 0 else 1) else if y=17 then 1 else sign x y

private theorem graph_table : ∀ x y : Fin 17, graph x y=graph y x := by decide +kernel

theorem graph_sym (x y : Nat) : graph x y=graph y x := by
  have h := graph_table ⟨x%17,Nat.mod_lt _ (by decide)⟩ ⟨y%17,Nat.mod_lt _ (by decide)⟩
  simpa [graph] using h

theorem sign_sym (x y : Nat) : sign x y=sign y x := by
  by_cases same : x=y
  · subst y; rfl
  · simp only [sign,if_neg same,if_neg (Ne.symm same),graph_sym x y]

private theorem cols : ∀ x y : Fin 18,
    total 18 (fun i => conference i x*conference i y)=(if x=y then 17 else 0) := by
  decide +kernel

theorem conference_gram (x : Nat) (hx : x<18) (y : Nat) (hy : y<18) :
    total 18 (fun i => conference i x*conference i y)=(if x=y then 17 else 0) := by
  simpa only [Fin.mk.injEq] using cols ⟨x,hx⟩ ⟨y,hy⟩

theorem sign_rows_zero : ∀ x : Fin 17, total 17 (sign x)=0 := by decide +kernel

theorem paley_spin_bound (z : Nat → Int) (zs : ∀ i, i<17 → z i=1 ∨ z i= -1) :
    8*total 17 (fun i => z i*correlation 17 sign z i) ≤ 561 := by
  let v := fun i => if i<17 then z i else 0
  have vz (i : Nat) (hi : i<17) : v i=z i := if_pos hi
  have edge : v 17=0 := by rfl
  have unit : total 18 (fun i => v i*v i)=17 := by
    change total 17 (fun i => v i*v i)+v 17*v 17=17
    rw [edge,Int.zero_mul,Int.add_zero]
    calc
      _ = total 17 (fun _ => (1:Int)) := by
        apply total_congr
        intro i hi
        rw [vz i hi]
        rcases zs i hi with h|h <;> rw [h] <;> decide
      _ = 17 := by decide
  have same (i : Nat) (hi : i<17) : correlation 18 conference v i=correlation 17 sign z i := by
    change total 17 (fun j => conference i j*v j)+conference i 17*v 17=_
    rw [edge,Int.mul_zero,Int.add_zero]
    apply total_congr
    intro j hj
    simp only [conference,if_neg (by omega : i≠17),if_neg (by omega : j≠17),vz j hj]
  have form : total 18 (fun i => v i*correlation 18 conference v i)=
      total 17 (fun i => z i*correlation 17 sign z i) := by
    change total 17 _+v 17*correlation 18 conference v 17=_
    rw [edge,Int.zero_mul,Int.add_zero]
    apply total_congr
    intro i hi
    rw [vz i hi,same i hi]
  have h := signed_quadratic_bound 18 17 4 conference v conference_gram
  rw [form,unit] at h
  exact h

end Erdos77PaleyRankOne

#print axioms Erdos77PaleyRankOne.graph_sym
#print axioms Erdos77PaleyRankOne.conference_gram
#print axioms Erdos77PaleyRankOne.sign_rows_zero
#print axioms Erdos77PaleyRankOne.paley_spin_bound
