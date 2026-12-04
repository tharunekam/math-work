import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

open scoped BigOperators

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_coordinate_complete_moment [Fintype K] [DecidableEq K] {χ : K → ℤ}
    (h0 : χ 0=1) (ha : ∀ x y,χ (x+y)=χ x*χ y) (hs : ∀ x,χ x=1 ∨ χ x= -1)
    (ho : ∀ t : K,(∑ a : K,χ (a*t))=if t=0 then (Fintype.card K:ℤ) else 0)
    (F J : K →+* K) (hF : ∀ v : K,F v=(J v)^2)
    (hcF : ∀ v : K,χ (F v)=χ v) (hcJ : ∀ v : K,χ (J v)=χ v) (c : K) (hc : χ c= -1) :
    oppositePairMoment (oppositeCoordinateMap F c)=
      4*(Fintype.card K:ℤ)^2-
        (if ∃ z : K,F z+z=1 then
          (oppositeFixed F).card*((oppositeFixed F).card+1:ℤ)*(Fintype.card K)
        else (oppositeFixed F).card*(1+χ 1)*(Fintype.card K)) := by
  classical
  let q : ℤ := Fintype.card K
  let H : ℤ := (oppositeFixed F).card
  let D := oppositeDirectionPairs F
  let ker := fun T : K => (Finset.univ.filter (fun u : K => oppositeLinear F T u=0)).card
  let W := fun p : K×K => if F (p.1+p.2)=p.1+p.2 then χ (p.1+p.2)⁻¹ else 0
  let phi := oppositeCoordinateMap F c
  have row (T S : K) : (∑ u : K,∑ v : K,if phi (T,u)=phi (S,v) then (1:ℤ) else 0)=
       (if T=S then q*(ker T:ℤ) else 0)+(if (T,S)∈D then q*(1-W (T,S)) else 0) := by
    rw [opposite_coordinate_pair_sum]
    by_cases he : T=S
    · subst S
      have hnot : (T,T)∉D := by simp [D,oppositeDirectionPairs]
      rw [if_pos rfl,if_pos rfl,if_neg hnot,add_zero,CharTwo.add_self_eq_zero,
        zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero,opposite_diagonal_pairs,Nat.cast_mul]
    · by_cases hG : oppositeTraceMap F T=oppositeTraceMap F S
      · have hm : (T,S)∈D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hG⟩
        rw [if_pos hG,if_neg he,zero_add,if_pos hm]
        have hd : T+S≠0 := fun h => he (CharTwo.add_eq_zero.mp h)
        have hh := opposite_cross_offset_exact h0 ha ho F J hF hcF hcJ T (T+S) c hc hd
          (show oppositeTraceMap F (T+(T+S))=oppositeTraceMap F T by rw [CharTwo.add_cancel_left,hG])
        rw [CharTwo.add_cancel_left] at hh
        exact hh
      · have hnot : (T,S)∉D := fun h => hG (Finset.mem_filter.mp h).2.2
        rw [if_neg hG,if_neg he,if_neg hnot,add_zero]
  have hdSum : (∑ T : K,∑ S : K, (if T=S then q*(ker T:ℤ) else 0))=q*(3*q-H) := by
    have hk := opposite_kernel_total F
    have hk' : (∑ T : K,(ker T:ℤ))+H=3*q := by
      exact_mod_cast hk
    calc
      _=∑ T : K,q*(ker T:ℤ) := by simp
      _=q*(∑ T : K,(ker T:ℤ)) := (Finset.mul_sum _ _ _).symm
      _=_ := by linear_combination q*hk'
  have hoSum : (∑ T : K,∑ S : K, if (T,S)∈D then q*(1-W (T,S)) else 0)=
      q*((D.card:ℤ)-∑ p∈D,W p) := calc
    _=∑ p : K×K, if p∈D then q*(1-W p) else 0 := (Fintype.sum_prod_type _).symm
    _=∑ p∈D,q*(1-W p) := Fintype.sum_ite_mem _ _
    _=_ := by rw [←Finset.mul_sum,Finset.sum_sub_distrib];simp
  have hsum : oppositePairMoment phi=q*(3*q-H)+q*((D.card:ℤ)-∑ p∈D,W p) := calc
    _=∑ T : K,∑ u : K,∑ S : K,∑ v : K, if phi (T,u)=phi (S,v) then 1 else 0 := by
      simp only [oppositePairMoment,Fintype.sum_prod_type]
    _=∑ T : K,∑ S : K,∑ u : K,∑ v : K, if phi (T,u)=phi (S,v) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro T _
      exact Finset.sum_comm
    _=_ := by simp_rw [row,Finset.sum_add_distrib];rw [hdSum,hoSum]
  have hds := opposite_directions_plus_exception F
  have hds' : (D.card:ℤ)+(oppositeASFiber F 1).card=q := by exact_mod_cast hds
  have hw : (∑ p∈D,W p)=if ∃ z : K,F z+z=1 then H*(H-1) else H*χ 1 :=
    (opposite_sum_special_differences F χ).trans (opposite_special_weight ha hs F hcF)
  rw [hw] at hsum
  rw [opposite_as_fiber_card] at hds'
  change oppositePairMoment phi=4*q^2-(if ∃ z : K,F z+z=1 then H*(H+1)*q else H*(1+χ 1)*q)
  by_cases h : ∃ z : K,F z+z=1
  · rw [if_pos h] at hsum hds' ⊢
    linear_combination hsum+q*hds'
  · rw [if_neg h] at hsum hds' ⊢
    simp only [Nat.cast_zero,add_zero] at hds'
    linear_combination hsum+q*hds'

theorem opposite_moment_sum_fibers {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) : oppositePairMoment f=∑ b : B,
      ((Finset.univ.filter (fun x : A => f x=b)).card:ℤ)^2 := by
  classical
  let n := fun b : B => (Finset.univ.filter (fun x : A => f x=b)).card
  have hr (x : A) : (∑ y : A, if f x=f y then (1:ℤ) else 0)=n (f x) := by
    simp only [n,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro y _
    rw [eq_comm]
  calc
    _=∑ x : A,(n (f x):ℤ) := Finset.sum_congr rfl (fun x _ => hr x)
    _=∑ b : B,∑ _x ∈ Finset.univ.filter (fun x : A => f x=b),(n b:ℤ) :=
      (Finset.sum_fiberwise' Finset.univ f (fun b => (n b:ℤ))).symm
    _=_ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_const,nsmul_eq_mul,pow_two]

theorem opposite_moment_transport {A B C D : Type*} [Fintype A] [Fintype B]
    [DecidableEq C] [DecidableEq D] (f : A → C) (g : B → D)
    (i : A ≃ B) (j : C → D) (hj : Function.Injective j) (h : ∀ x,j (f x)=g (i x)) :
    oppositePairMoment f=oppositePairMoment g := by
  classical
  calc
    _=∑ x : A,∑ y : A,if g (i x)=g (i y) then (1:ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [←h,←h,hj.eq_iff]
    _=∑ x : A,∑ y : B,if g (i x)=g y then (1:ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      exact i.sum_comp (fun y => if g (i x)=g y then (1:ℤ) else 0)
    _=_ := i.sum_comp (fun x => ∑ y : B,if g x=g y then (1:ℤ) else 0)

end MathFleet.W23.A401119
