import Regular15SharpCounts
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.RegularFifteenCoreCounts
open Quartic

def value (t : ℝ) (x : Quartic) : ℝ := x.a+x.b*t+x.c*t^2+x.d*t^3

@[simp] theorem value_add (t : ℝ) (x y : Quartic) :
    value t (add x y)=value t x+value t y := by
  simp [value,add] <;> ring

@[simp] theorem value_sub (t : ℝ) (x y : Quartic) :
    value t (sub x y)=value t x-value t y := by
  simp [value,sub] <;> ring

@[simp] theorem value_scale (t : ℝ) (s : ℤ) (x : Quartic) :
    value t (scale s x)=(s:ℝ)*value t x := by
  simp [value,scale] <;> ring

theorem value_timesT {t : ℝ} (ht : t^4+t^3-4*t^2-4*t+1=0) (x : Quartic) :
    value t (timesT x)=t*value t x := by
  simp only [value,timesT,Int.cast_neg,Int.cast_add,Int.cast_sub,Int.cast_mul,
             Int.cast_ofNat]
  linear_combination -(x.d:ℝ)*ht

theorem value_mul {t : ℝ} (ht : t^4+t^3-4*t^2-4*t+1=0) (x y : Quartic) :
    value t (mul x y)=value t x*value t y := by
  simp only [mul,value_add,value_timesT ht,value_scale]
  unfold value
  ring

private def adj (x : Quartic) : Quartic :=
  let v := timesT x
  let w := timesT v
  let s := timesT w
  ⟨minor v w s, -minor x w s, minor x v s, -minor x v w⟩

theorem value_ne_of_norm {t : ℝ} (ht : t^4+t^3-4*t^2-4*t+1=0)
    {x : Quartic} (hn : x.norm≠0) : value t x≠0 := by
  have mulId : value t x*value t (adj x)=(x.norm:ℝ) := by
    rw [←value_mul ht]
    simp only [value,mul,scale,add,timesT,adj,norm,minor,Int.cast_neg,Int.cast_add,
               Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    ring
  intro h
  rw [h,zero_mul] at mulId
  apply hn
  exact_mod_cast mulId.symm

theorem separated_injective {t : ℝ} (ht : t^4+t^3-4*t^2-4*t+1=0)
    (xs : List Quartic) (checked : separated xs=true) :
    Set.InjOn (value t) (↑xs.toFinset : Set Quartic) := by
  classical
  intro x hx y hy same
  have first := (List.all_eq_true.mp checked) x (List.mem_toFinset.mp hx)
  have flags := of_decide_eq_true ((List.all_eq_true.mp first) y (List.mem_toFinset.mp hy))
  rcases flags with eq | nonzero
  · exact eq
  · exact False.elim ((value_ne_of_norm ht nonzero) (by rw [value_sub,same,sub_self]))

theorem evaluated_card {t : ℝ} (ht : t^4+t^3-4*t^2-4*t+1=0)
    (xs : List Quartic) (checked : separated xs=true) :
    (xs.toFinset.image (value t)).card=xs.toFinset.card :=
  Finset.card_image_of_injOn (separated_injective ht xs checked)

#print axioms value_mul
#print axioms value_ne_of_norm
#print axioms evaluated_card

end Erdos132.RegularFifteenCoreCounts
