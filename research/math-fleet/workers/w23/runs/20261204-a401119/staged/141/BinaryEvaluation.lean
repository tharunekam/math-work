import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.BinaryTrace
import FleetResearch.W23.A401119.BinaryPair
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

theorem as_weight_step {W B T b X : K} (ih : W^2+W=B*X+b*T^2) :
    (W+B*X)^2+(W+B*X)=(B^2+b)*X^2+b*(T+X)^2 := by
  have hcancel (u v : K) : (u+v)+u=v := by
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  calc
    (W+B*X)^2+(W+B*X)=((W^2+W)+B*X)+(B*X)^2 := by rw [as_square_add]; ring
    _ = b*T^2+B^2*X^2 := by rw [ih,hcancel,mul_pow]
    _ = (B^2*X^2+b*T^2)+(b*X^2+b*X^2) := by
      rw [CharTwo.add_self_eq_zero,add_zero,add_comm]
    _ = (B^2+b)*X^2+b*(T+X)^2 := by rw [as_square_add]; ring

theorem asWeighted_artinSchreier (a β : K) (n : ℕ) :
    (asWeighted a β n)^2+asWeighted a β n=
      asTraceSum n β*a^(2^n)+β*(asTraceSum n a)^2 := by
  induction n with
  | zero => simp [asWeighted,asTraceSum]
  | succ n ih =>
    have hs:=as_weight_step ih
    rw [asTraceSum_shift,as_frob_succ,←asTraceSum_succ] at hs
    exact hs

theorem exists_artinSchreier_iff_trace_zero {n : ℕ} {β : K}
    (hfix : ∀ x : K, x^(2^n)=x) (hβ : asTraceSum n β=1) (a : K) :
    (∃ y : K, y^2+y=a) ↔ asTraceSum n a=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [asTraceSum_artinSchreier,hfix,CharTwo.add_self_eq_zero]
  · intro ha
    refine ⟨asWeighted a β n,?_⟩
    rw [asWeighted_artinSchreier,hβ,hfix,ha]
    simp

theorem galoisField_artinSchreier_iff {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ asTraceSum n a=0 := by
  obtain ⟨β,hβ⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 n) 1
  have hβ' : asTraceSum n β=1 := by rw [←algebraMap_trace_eq_asTraceSum hn,hβ,map_one]
  apply exists_artinSchreier_iff_trace_zero (β:=β) _ hβ'
  intro x
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  rw [←GaloisField.card 2 n hn,Nat.card_eq_fintype_card,FiniteField.pow_card]

theorem galoisField_artinSchreier_iff_algebraTrace {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ Algebra.trace (ZMod 2) (GaloisField 2 n) a=0 := by
  rw [galoisField_artinSchreier_iff hn,←algebraMap_trace_eq_asTraceSum hn]
  constructor
  · intro h
    apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

def pairCenter (x : K) : K := x^2+x

theorem pair_center_translate (x : K) : pairCenter (x+1)=pairCenter x := by
  have hs : (x+1)^2=x^2+1 := by
    change (x+1)^(2^1)=x^(2^1)+1
    rw [add_pow_char_pow,one_pow]
  unfold pairCenter
  rw [hs,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

theorem dickson_pair_eval (x : K) (d : ℕ) :
    dicksonPairValue (pairCenter x) d = (x+1)^d+x^d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [dicksonPairValue,CharTwo.add_self_eq_zero]
  | one => simp [dicksonPairValue,add_right_comm,CharTwo.add_self_eq_zero]
  | more d h0 h1 =>
    have H (a : K) : a + pairCenter a = a^2 := by
      unfold pairCenter
      rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
    have hs (a : K) : a^(d+1)+pairCenter a*a^d=a^(d+2) := by
      calc
        a^(d+1)+pairCenter a*a^d = a^d*(a+pairCenter a) := by rw [pow_succ a d]; ring
        _ = a^(d+2) := by rw [H,pow_add]
    rw [dicksonPairValue,h1,h0]
    calc
      (x+1)^(d+1)+x^(d+1)+pairCenter x*((x+1)^d+x^d) =
          ((x+1)^(d+1)+pairCenter (x+1)*(x+1)^d)+(x^(d+1)+pairCenter x*x^d) := by
            rw [pair_center_translate]; ring
      _ = _ := by rw [hs,hs]

theorem pair_center_eq_iff {x y : K} : pairCenter x=pairCenter y ↔ x=y ∨ x=y+1 := by
  constructor
  · intro h
    have hh : pairCenter x+pairCenter y=0 := CharTwo.add_eq_zero.mpr h
    have hs : (x+y)^2=x^2+y^2 := by
      change (x+y)^(2^1)=x^(2^1)+y^(2^1)
      rw [add_pow_char_pow]
    have hprod : (x+y)*(x+y+1)=0 := by
      calc
        (x+y)*(x+y+1) = (x+y)^2+(x+y) := by ring
        _ = pairCenter x+pairCenter y := by rw [hs]; unfold pairCenter; ring
        _ = 0 := hh
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact Or.inl (CharTwo.add_eq_zero.mp h0)
    · rw [add_assoc] at h1
      exact Or.inr (CharTwo.add_eq_zero.mp h1)
  · intro h
    rcases h with h | h
    · rw [h]
    · rw [h,pair_center_translate]

end

section

open OMA.S_oeis_a401119

theorem pair_center_fiber_twice {K : Type*} [Field K] [Finite K] [CharP K 2]
    (d : ℕ) (b : K) :
    Set.ncard {x : K | (x+1)^d+x^d=b} =
      2 * Set.ncard {u : K | (∃ x : K, pairCenter x=u) ∧ dicksonPairValue u d=b} := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let C := Finset.univ.filter (fun x : K => (x+1)^d+x^d=b)
  let U := C.image pairCenter
  have hC : (C : Set K) = {x : K | (x+1)^d+x^d=b} := by ext x; simp [C]
  have hU : (U : Set K) = {u : K | (∃ x : K, pairCenter x=u) ∧ dicksonPairValue u d=b} := by
    ext u
    constructor
    · intro hu
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      refine ⟨⟨x,rfl⟩,?_⟩
      rw [dickson_pair_eval]
      exact (Finset.mem_filter.mp hx).2
    · rintro ⟨⟨x,rfl⟩, hx⟩
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(dickson_pair_eval x d).symm.trans hx⟩,rfl⟩
  have hmaps : ∀ x ∈ C, pairCenter x ∈ U := fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have hcount : ∀ u ∈ U, (C.filter (fun x => pairCenter x=u)).card=2 := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    have hx1 : x+1 ∈ C := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [CharTwo.add_cancel_right,add_comm]
      exact (Finset.mem_filter.mp hx).2
    have hset : C.filter (fun y => pairCenter y=pairCenter x) = {x,x+1} := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,pair_center_eq_iff]
      constructor
      · exact And.right
      · intro hy
        refine ⟨?_,hy⟩
        rcases hy with rfl | rfl
        · exact hx
        · exact hx1
    have hne : x≠x+1 := by
      intro h
      exact zero_ne_one (add_left_cancel (show x+0=x+1 by simpa only [add_zero] using h))
    rw [hset,Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hne),
      Finset.card_singleton]
  rw [← hC,← hU,Set.ncard_coe_finset,Set.ncard_coe_finset]
  calc
    C.card = ∑ u ∈ U, (C.filter (fun x => pairCenter x=u)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _u ∈ U, 2 := Finset.sum_congr rfl hcount
    _ = 2*U.card := by simp [Nat.mul_comm]

end

end MathFleet.W23.A401119
