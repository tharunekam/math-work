import Mathlib

/-!
Shared exact arithmetic adapter for the recovered A164735 coverage bridge by
Billy Lubanski. The definitions below reproduce its finite threshold K,
truncated differences E, center count, and endpoint correction without adding
full-width or support hypotheses. This file is a research draft awaiting the
pinned Lean compiler; it is not an official checker receipt.
-/

namespace MathFleetW11.KaprekarThresholdAdapter
open Finset

def K (h : Fin 10 → ℕ) (d : ℕ) : ℕ :=
  (univ.filter (fun j : Fin 10 => j.val+d<10)).sup
    (fun j => min (∑ k ∈ univ.filter (fun k : Fin 10 => k≤j), h k)
      (∑ k ∈ univ.filter (fun k : Fin 10 => j.val+d≤k.val), h k))

def E (h : Fin 10 → ℕ) (d : ℕ) : ℕ := if d=0 then 0 else K h d-K h (d+1)

def Z (n : ℕ) (h : Fin 10 → ℕ) : ℕ := n-2*∑ j ∈ range 10, E h j

def I (i j : ℕ) : ℤ := if j=i then 1 else 0

def Output (n : ℕ) (h k : Fin 10 → ℕ) (L H : ℕ) : Prop :=
  ∀ i : Fin 10, (k i : ℤ) = (E h i.val : ℤ)+(E h (9-i.val) : ℤ)+
    (if i.val=9 then (Z n h : ℤ) else 0)+
    (I i.val (10-H)-I i.val (9-H)+I i.val (L-1)-I i.val L)

def Edge (n : ℕ) (h k : Fin 10 → ℕ) : Prop :=
  ∃ L H : ℕ, 0<E h L ∧ 0<E h H ∧
    (∀ d, 0<E h d → L≤d ∧ d≤H) ∧ Output n h k L H

theorem univ_fin10 : (univ : Finset (Fin 10))={0,1,2,3,4,5,6,7,8,9} := by
  decide

theorem K_zero_of_ge (h : Fin 10 → ℕ) {d : ℕ} (hd : 10≤d) : K h d=0 := by
  have he : (univ.filter (fun j : Fin 10 => j.val+d<10))=∅ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    omega
  simp only [K, he, sup_empty, bot_eq_zero]

theorem E_zero (h : Fin 10 → ℕ) : E h 0=0 := by simp [E]

theorem E_zero_of_ge (h : Fin 10 → ℕ) {d : ℕ} (hd : 10≤d) : E h d=0 := by
  have hn : d≠0 := by omega
  simp [E, hn, K_zero_of_ge h hd]

theorem positive_E_bounds (h : Fin 10 → ℕ) {d : ℕ} (hd : 0<E h d) :
    1≤d ∧ d≤9 := by
  have hn : d≠0 := by intro h0; subst d; simpa [E] using hd
  have ht : d<10 := by
    by_contra h10
    have hz := E_zero_of_ge h (by omega : 10≤d)
    omega
  omega

theorem cast_sub_max (a b : ℕ) : ((a-b : ℕ) : ℤ)=max ((a : ℤ)-b) 0 := by
  by_cases hab : b≤a
  · rw [Nat.cast_sub hab, max_eq_left (by omega)]
  · have hab' : a≤b := by omega
    rw [Nat.sub_eq_zero_of_le hab', Nat.cast_zero, max_eq_right (by omega)]

theorem cast_E (h : Fin 10 → ℕ) {d : ℕ} (hd : d≠0) :
    (E h d : ℤ)=max ((K h d : ℤ)-(K h (d+1) : ℤ)) 0 := by
  simp only [E, if_neg hd, cast_sub_max]

theorem cast_indicator (i j : ℕ) :
    I i j=(if (j : ℤ)=(i : ℤ) then 1 else 0) := by
  simp [I]

theorem cast_correction (L H i : ℕ) (hl : 1≤L) (hh : H≤9) :
    I i (10-H)-I i (9-H)+I i (L-1)-I i L =
      (if (10 : ℤ)-(H : ℤ)=(i : ℤ) then 1 else 0)-
      (if (9 : ℤ)-(H : ℤ)=(i : ℤ) then 1 else 0)+
      (if (L : ℤ)-1=(i : ℤ) then 1 else 0)-
      (if (L : ℤ)=(i : ℤ) then 1 else 0) := by
  simp only [cast_indicator, Nat.cast_sub (show H≤10 by omega),
    Nat.cast_sub hh, Nat.cast_sub hl, Nat.cast_ofNat, Nat.cast_one]

theorem output_cast (n : ℕ) (h k : Fin 10 → ℕ) (L H : ℕ)
    (hl : 1≤L) (hh : H≤9) (ho : Output n h k L H) (i : Fin 10) :
    (k i : ℤ) = (E h i.val : ℤ)+(E h (9-i.val) : ℤ)+
      (if i.val=9 then (Z n h : ℤ) else 0)+
      ((if (10 : ℤ)-(H : ℤ)=(i.val : ℤ) then 1 else 0)-
       (if (9 : ℤ)-(H : ℤ)=(i.val : ℤ) then 1 else 0)+
       (if (L : ℤ)-1=(i.val : ℤ) then 1 else 0)-
       (if (L : ℤ)=(i.val : ℤ) then 1 else 0)) := by
  rw [ho i, cast_correction L H i.val hl hh]

theorem nat_sup_eq_max (a b : ℕ) : (a ⊔ b : ℕ)=max a b := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K1 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 1 : ℤ) = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((0 : ℤ) + (h 0 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-((0 : ℤ) + (h 0 : ℤ))=((h 1 : ℤ) + ((h 2 : ℤ) + ((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))))))) := by omega
  have tail1 : (n : ℤ)-(((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ))=((h 2 : ℤ) + ((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))))) := by omega
  have tail2 : (n : ℤ)-((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))=((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))))) := by omega
  have tail3 : (n : ℤ)-(((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))=((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))) := by omega
  have tail4 : (n : ℤ)-((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))=((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))) := by omega
  have tail5 : (n : ℤ)-(((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))=((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by omega
  have tail6 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail7 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail8 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 1=(max (min (h 0) ((h 1 + (h 2 + (h 3 + (h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9)))))))))) (max (min ((h 0 + h 1)) ((h 2 + (h 3 + (h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9))))))))) (max (min ((h 0 + (h 1 + h 2))) ((h 3 + (h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9)))))))) (max (min ((h 0 + (h 1 + (h 2 + h 3)))) ((h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9))))))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + h 4))))) ((h 5 + (h 6 + (h 7 + (h 8 + h 9)))))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + h 5)))))) ((h 6 + (h 7 + (h 8 + h 9))))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + h 6))))))) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + (h 6 + h 7)))))))) ((h 8 + h 9))) (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + (h 6 + (h 7 + h 8))))))))) (h 9)))))))))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2, tail3, tail4, tail5, tail6, tail7, tail8]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 1 : ℤ) + ((h 2 : ℤ) + ((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))))))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K2 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 2 : ℤ) = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-(((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ))=((h 2 : ℤ) + ((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))))) := by omega
  have tail1 : (n : ℤ)-((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))=((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))))) := by omega
  have tail2 : (n : ℤ)-(((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))=((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))) := by omega
  have tail3 : (n : ℤ)-((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))=((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))) := by omega
  have tail4 : (n : ℤ)-(((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))=((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by omega
  have tail5 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail6 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail7 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 2=(max (min (h 0) ((h 2 + (h 3 + (h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9))))))))) (max (min ((h 0 + h 1)) ((h 3 + (h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9)))))))) (max (min ((h 0 + (h 1 + h 2))) ((h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9))))))) (max (min ((h 0 + (h 1 + (h 2 + h 3)))) ((h 5 + (h 6 + (h 7 + (h 8 + h 9)))))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + h 4))))) ((h 6 + (h 7 + (h 8 + h 9))))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + h 5)))))) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + h 6))))))) ((h 8 + h 9))) (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + (h 6 + h 7)))))))) (h 9))))))))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2, tail3, tail4, tail5, tail6, tail7]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 2 : ℤ) + ((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K3 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 3 : ℤ) = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))=((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))))) := by omega
  have tail1 : (n : ℤ)-(((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))=((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))) := by omega
  have tail2 : (n : ℤ)-((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))=((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))) := by omega
  have tail3 : (n : ℤ)-(((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))=((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by omega
  have tail4 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail5 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail6 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 3=(max (min (h 0) ((h 3 + (h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9)))))))) (max (min ((h 0 + h 1)) ((h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9))))))) (max (min ((h 0 + (h 1 + h 2))) ((h 5 + (h 6 + (h 7 + (h 8 + h 9)))))) (max (min ((h 0 + (h 1 + (h 2 + h 3)))) ((h 6 + (h 7 + (h 8 + h 9))))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + h 4))))) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + h 5)))))) ((h 8 + h 9))) (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + h 6))))))) (h 9)))))))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2, tail3, tail4, tail5, tail6]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K4 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 4 : ℤ) = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-(((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))=((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))) := by omega
  have tail1 : (n : ℤ)-((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))=((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))) := by omega
  have tail2 : (n : ℤ)-(((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))=((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by omega
  have tail3 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail4 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail5 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 4=(max (min (h 0) ((h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9))))))) (max (min ((h 0 + h 1)) ((h 5 + (h 6 + (h 7 + (h 8 + h 9)))))) (max (min ((h 0 + (h 1 + h 2))) ((h 6 + (h 7 + (h 8 + h 9))))) (max (min ((h 0 + (h 1 + (h 2 + h 3)))) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + h 4))))) ((h 8 + h 9))) (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + h 5)))))) (h 9))))))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2, tail3, tail4, tail5]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K5 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 5 : ℤ) = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))=((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))) := by omega
  have tail1 : (n : ℤ)-(((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))=((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by omega
  have tail2 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail3 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail4 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 5=(max (min (h 0) ((h 5 + (h 6 + (h 7 + (h 8 + h 9)))))) (max (min ((h 0 + h 1)) ((h 6 + (h 7 + (h 8 + h 9))))) (max (min ((h 0 + (h 1 + h 2))) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + (h 1 + (h 2 + h 3)))) ((h 8 + h 9))) (min ((h 0 + (h 1 + (h 2 + (h 3 + h 4))))) (h 9)))))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2, tail3, tail4]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K6 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 6 : ℤ) = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-(((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))=((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by omega
  have tail1 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail2 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail3 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 6=(max (min (h 0) ((h 6 + (h 7 + (h 8 + h 9))))) (max (min ((h 0 + h 1)) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + (h 1 + h 2))) ((h 8 + h 9))) (min ((h 0 + (h 1 + (h 2 + h 3)))) (h 9))))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2, tail3]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K7 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 7 : ℤ) = (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail1 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail2 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 7=(max (min (h 0) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + h 1)) ((h 8 + h 9))) (min ((h 0 + (h 1 + h 2))) (h 9)))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K8 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 8 : ℤ) = (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail1 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 8=(max (min (h 0) ((h 8 + h 9))) (min ((h 0 + h 1)) (h 9))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 8 : ℤ) + (h 9 : ℤ)) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K9 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 9 : ℤ) = (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 9=(min (h 0) (h 9)) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) (h 9 : ℤ) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K10 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((0 : ℤ) = (K h 10 : ℤ)) := by
  simp [K_zero_of_ge h (show 10≤10 by decide)]

structure PhaseFacts (n : ℕ) (h k : Fin 10 → ℕ) (L H : ℕ) : Prop where
  k1 : ((K h 1 : ℤ) = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((0 : ℤ) + (h 0 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k2 : ((K h 2 : ℤ) = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k3 : ((K h 3 : ℤ) = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k4 : ((K h 4 : ℤ) = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k5 : ((K h 5 : ℤ) = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k6 : ((K h 6 : ℤ) = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k7 : ((K h 7 : ℤ) = (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k8 : ((K h 8 : ℤ) = (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k9 : ((K h 9 : ℤ) = (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k10 : ((0 : ℤ) = (K h 10 : ℤ))
  e0 : ((E h 0 : ℤ) = (0 : ℤ))
  e1 : ((E h 1 : ℤ) = (max ((K h 1 : ℤ) - (K h 2 : ℤ)) (0 : ℤ)))
  e2 : ((E h 2 : ℤ) = (max ((K h 2 : ℤ) - (K h 3 : ℤ)) (0 : ℤ)))
  e3 : ((E h 3 : ℤ) = (max ((K h 3 : ℤ) - (K h 4 : ℤ)) (0 : ℤ)))
  e4 : ((E h 4 : ℤ) = (max ((K h 4 : ℤ) - (K h 5 : ℤ)) (0 : ℤ)))
  e5 : ((E h 5 : ℤ) = (max ((K h 5 : ℤ) - (K h 6 : ℤ)) (0 : ℤ)))
  e6 : ((E h 6 : ℤ) = (max ((K h 6 : ℤ) - (K h 7 : ℤ)) (0 : ℤ)))
  e7 : ((E h 7 : ℤ) = (max ((K h 7 : ℤ) - (K h 8 : ℤ)) (0 : ℤ)))
  e8 : ((E h 8 : ℤ) = (max ((K h 8 : ℤ) - (K h 9 : ℤ)) (0 : ℤ)))
  e9 : ((E h 9 : ℤ) = (max ((K h 9 : ℤ) - (K h 10 : ℤ)) (0 : ℤ)))
  center : ((Z n h : ℤ) = (max ((n : ℤ) - ((2 : ℤ) * ((E h 0 : ℤ) + (E h 1 : ℤ) + (E h 2 : ℤ) + (E h 3 : ℤ) + (E h 4 : ℤ) + (E h 5 : ℤ) + (E h 6 : ℤ) + (E h 7 : ℤ) + (E h 8 : ℤ) + (E h 9 : ℤ)))) (0 : ℤ)))
  lpos : ((L : ℤ) ≥ (1 : ℤ))
  l_le_h : ((L : ℤ) ≤ (H : ℤ))
  hbound : ((H : ℤ) ≤ (9 : ℤ))
  l_support : ((((L : ℤ) = (1 : ℤ)) ∧ ((E h 1 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (2 : ℤ)) ∧ ((E h 2 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (3 : ℤ)) ∧ ((E h 3 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (4 : ℤ)) ∧ ((E h 4 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (5 : ℤ)) ∧ ((E h 5 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (6 : ℤ)) ∧ ((E h 6 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (7 : ℤ)) ∧ ((E h 7 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (8 : ℤ)) ∧ ((E h 8 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (9 : ℤ)) ∧ ((E h 9 : ℤ) > (0 : ℤ))))
  h_support : ((((H : ℤ) = (1 : ℤ)) ∧ ((E h 1 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (2 : ℤ)) ∧ ((E h 2 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (3 : ℤ)) ∧ ((E h 3 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (4 : ℤ)) ∧ ((E h 4 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (5 : ℤ)) ∧ ((E h 5 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (6 : ℤ)) ∧ ((E h 6 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (7 : ℤ)) ∧ ((E h 7 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (8 : ℤ)) ∧ ((E h 8 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (9 : ℤ)) ∧ ((E h 9 : ℤ) > (0 : ℤ))))
  supp1 : (((E h 1 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (1 : ℤ)) ∧ ((H : ℤ) ≥ (1 : ℤ))))
  supp2 : (((E h 2 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (2 : ℤ)) ∧ ((H : ℤ) ≥ (2 : ℤ))))
  supp3 : (((E h 3 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (3 : ℤ)) ∧ ((H : ℤ) ≥ (3 : ℤ))))
  supp4 : (((E h 4 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (4 : ℤ)) ∧ ((H : ℤ) ≥ (4 : ℤ))))
  supp5 : (((E h 5 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (5 : ℤ)) ∧ ((H : ℤ) ≥ (5 : ℤ))))
  supp6 : (((E h 6 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (6 : ℤ)) ∧ ((H : ℤ) ≥ (6 : ℤ))))
  supp7 : (((E h 7 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (7 : ℤ)) ∧ ((H : ℤ) ≥ (7 : ℤ))))
  supp8 : (((E h 8 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (8 : ℤ)) ∧ ((H : ℤ) ≥ (8 : ℤ))))
  supp9 : (((E h 9 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (9 : ℤ)) ∧ ((H : ℤ) ≥ (9 : ℤ))))
  out0 : ((k 0 : ℤ) = ((((E h 0 : ℤ) + (E h 9 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out1 : ((k 1 : ℤ) = ((((E h 1 : ℤ) + (E h 8 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out2 : ((k 2 : ℤ) = ((((E h 2 : ℤ) + (E h 7 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out3 : ((k 3 : ℤ) = ((((E h 3 : ℤ) + (E h 6 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out4 : ((k 4 : ℤ) = ((((E h 4 : ℤ) + (E h 5 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out5 : ((k 5 : ℤ) = ((((E h 5 : ℤ) + (E h 4 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out6 : ((k 6 : ℤ) = ((((E h 6 : ℤ) + (E h 3 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out7 : ((k 7 : ℤ) = ((((E h 7 : ℤ) + (E h 2 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out8 : ((k 8 : ℤ) = ((((E h 8 : ℤ) + (E h 1 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out9 : ((k 9 : ℤ) = ((((E h 9 : ℤ) + (E h 0 : ℤ)) + (Z n h : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem phase_facts (n : ℕ) (h k : Fin 10 → ℕ) (L H : ℕ)
    (hw : (∑ j, h j)=n) (hL : 0<E h L) (hH : 0<E h H)
    (hs : ∀ d, 0<E h d → L≤d ∧ d≤H) (ho : Output n h k L H) :
    PhaseFacts n h k L H := by
  have hLb := positive_E_bounds h hL
  have hHb := positive_E_bounds h hH
  have hLH := (hs L hL).2
  have hLp := hLb.1
  have hLu := hLb.2
  have hHp := hHb.1
  have hHu := hHb.2
  refine {
    k1 := cast_K1 n h hw
    k2 := cast_K2 n h hw
    k3 := cast_K3 n h hw
    k4 := cast_K4 n h hw
    k5 := cast_K5 n h hw
    k6 := cast_K6 n h hw
    k7 := cast_K7 n h hw
    k8 := cast_K8 n h hw
    k9 := cast_K9 n h hw
    k10 := cast_K10 n h hw
    e0 := by simp [E]
    e1 := by simpa using cast_E h (d:=1) (by decide)
    e2 := by simpa using cast_E h (d:=2) (by decide)
    e3 := by simpa using cast_E h (d:=3) (by decide)
    e4 := by simpa using cast_E h (d:=4) (by decide)
    e5 := by simpa using cast_E h (d:=5) (by decide)
    e6 := by simpa using cast_E h (d:=6) (by decide)
    e7 := by simpa using cast_E h (d:=7) (by decide)
    e8 := by simpa using cast_E h (d:=8) (by decide)
    e9 := by simpa using cast_E h (d:=9) (by decide)
    center := by simp [Z, cast_sub_max, sum_range_succ, Nat.cast_add, Nat.cast_mul]
    lpos := by omega
    l_le_h := by omega
    hbound := by omega
    l_support := by interval_cases L <;> norm_num at * <;> omega
    h_support := by interval_cases H <;> norm_num at * <;> omega
    supp1 := by intro hd; have hb := hs 1 (by omega); constructor <;> omega
    supp2 := by intro hd; have hb := hs 2 (by omega); constructor <;> omega
    supp3 := by intro hd; have hb := hs 3 (by omega); constructor <;> omega
    supp4 := by intro hd; have hb := hs 4 (by omega); constructor <;> omega
    supp5 := by intro hd; have hb := hs 5 (by omega); constructor <;> omega
    supp6 := by intro hd; have hb := hs 6 (by omega); constructor <;> omega
    supp7 := by intro hd; have hb := hs 7 (by omega); constructor <;> omega
    supp8 := by intro hd; have hb := hs 8 (by omega); constructor <;> omega
    supp9 := by intro hd; have hb := hs 9 (by omega); constructor <;> omega
    out0 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 0
    out1 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 1
    out2 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 2
    out3 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 3
    out4 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 4
    out5 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 5
    out6 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 6
    out7 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 7
    out8 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 8
    out9 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 9
  }

end MathFleetW11.KaprekarThresholdAdapter
