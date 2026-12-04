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


/-!
Parameter reconstruction for the exact exceptional Kaprekar histogram families.
This is a supporting lemma for the existing coverage target, not a new reduction
or a standalone completion claim. Source reviewed; awaiting Lean compilation.
-/

namespace MathFleetW11.KaprekarCoverage

def phaseA (a b c : ℕ) : Fin 10 → ℕ :=
  ![1, a, 0, b+1, c+2, c+1, b+2, 0, a+1, 0]

def phaseB (a b c : ℕ) : Fin 10 → ℕ :=
  ![1, c, a+2, b+1, 0, 0, b+1, a+1, c+2, 0]

def phaseC (a b c : ℕ) : Fin 10 → ℕ :=
  ![0, 0, c+2, b+1, a+1, a+1, b+2, c, 1, 0]

def KnownFamilyNat (h : Fin 10 → ℕ) : Prop :=
  (h 0 = 1 ∧ h 2 = 0 ∧ h 7 = 0 ∧ h 9 = 0 ∧
    1 ≤ h 3 ∧ 2 ≤ h 4 ∧ h 5 + 1 = h 4 ∧
    h 6 = h 3 + 1 ∧ h 8 = h 1 + 1) ∨
  (h 0 = 1 ∧ h 4 = 0 ∧ h 5 = 0 ∧ h 9 = 0 ∧
    2 ≤ h 2 ∧ 1 ≤ h 3 ∧ h 6 = h 3 ∧
    h 7 + 1 = h 2 ∧ h 8 = h 1 + 2) ∨
  (h 0 = 0 ∧ h 1 = 0 ∧ h 8 = 1 ∧ h 9 = 0 ∧
    2 ≤ h 2 ∧ 1 ≤ h 3 ∧ 1 ≤ h 4 ∧
    h 5 = h 4 ∧ h 6 = h 3 + 1 ∧ h 7 + 2 = h 2)

/-- The integer predicate is exactly the arithmetic model's predicate. -/
def KnownFamilyInt (h : Fin 10 → ℤ) : Prop :=
  (h 0 = 1 ∧ h 2 = 0 ∧ h 7 = 0 ∧ h 9 = 0 ∧
    1 ≤ h 3 ∧ 2 ≤ h 4 ∧ h 5 = h 4 - 1 ∧
    h 6 = h 3 + 1 ∧ h 8 = h 1 + 1) ∨
  (h 0 = 1 ∧ h 4 = 0 ∧ h 5 = 0 ∧ h 9 = 0 ∧
    2 ≤ h 2 ∧ 1 ≤ h 3 ∧ h 6 = h 3 ∧
    h 7 = h 2 - 1 ∧ h 8 = h 1 + 2) ∨
  (h 0 = 0 ∧ h 1 = 0 ∧ h 8 = 1 ∧ h 9 = 0 ∧
    2 ≤ h 2 ∧ 1 ≤ h 3 ∧ 1 ≤ h 4 ∧
    h 5 = h 4 ∧ h 6 = h 3 + 1 ∧ h 7 = h 2 - 2)

theorem knownFamily_nat_of_int (h : Fin 10 → ℕ)
    (hh : KnownFamilyInt (fun i => (h i : ℤ))) : KnownFamilyNat h := by
  dsimp only [KnownFamilyInt] at hh
  dsimp only [KnownFamilyNat]
  rcases hh with hA | hB | hC
  · rcases hA with ⟨h0, h2, h7, h9, h3, h4, h5, h6, h8⟩
    left
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  · rcases hB with ⟨h0, h4, h5, h9, h2, h3, h6, h7, h8⟩
    right; left
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  · rcases hC with ⟨h0, h1, h8, h9, h2, h3, h4, h5, h6, h7⟩
    right; right
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩

theorem sum_phaseA (a b c : ℕ) :
    (∑ i : Fin 10, phaseA a b c i) = 8 + 2*(a+b+c) := by
  simp [phaseA, Fin.sum_univ_succ] <;> omega

theorem sum_phaseB (a b c : ℕ) :
    (∑ i : Fin 10, phaseB a b c i) = 8 + 2*(a+b+c) := by
  simp [phaseB, Fin.sum_univ_succ] <;> omega

theorem sum_phaseC (a b c : ℕ) :
    (∑ i : Fin 10, phaseC a b c i) = 8 + 2*(a+b+c) := by
  simp [phaseC, Fin.sum_univ_succ] <;> omega

theorem knownFamily_witness (h : Fin 10 → ℕ) (hh : KnownFamilyNat h) :
    ∃ a b c : ℕ, h = phaseA a b c ∨ h = phaseB a b c ∨ h = phaseC a b c := by
  rcases hh with hA | hB | hC
  · rcases hA with ⟨h0, h2, h7, h9, h3, h4, h5, h6, h8⟩
    refine ⟨h 1, h 3 - 1, h 4 - 2, Or.inl ?_⟩
    funext i
    fin_cases i <;> simp [phaseA] <;> omega
  · rcases hB with ⟨h0, h4, h5, h9, h2, h3, h6, h7, h8⟩
    refine ⟨h 2 - 2, h 3 - 1, h 1, Or.inr (Or.inl ?_)⟩
    funext i
    fin_cases i <;> simp [phaseB] <;> omega
  · rcases hC with ⟨h0, h1, h8, h9, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h 4 - 1, h 3 - 1, h 2 - 2, Or.inr (Or.inr ?_)⟩
    funext i
    fin_cases i <;> simp [phaseC] <;> omega

theorem knownFamily_with_width (h : Fin 10 → ℕ) (n : ℕ)
    (hw : (∑ i : Fin 10, h i) = n) (hh : KnownFamilyNat h) :
    ∃ a b c : ℕ, 8 + 2*(a+b+c) = n ∧
      (h = phaseA a b c ∨ h = phaseB a b c ∨ h = phaseC a b c) := by
  obtain ⟨a, b, c, hf⟩ := knownFamily_witness h hh
  refine ⟨a, b, c, ?_, hf⟩
  have hs : (∑ i : Fin 10, h i) = 8 + 2*(a+b+c) := by
    rcases hf with rfl | rfl | rfl
    · exact sum_phaseA a b c
    · exact sum_phaseB a b c
    · exact sum_phaseC a b c
  exact hs.symm.trans hw

theorem knownFamily_int_with_width (h : Fin 10 → ℕ) (n : ℕ)
    (hw : (∑ i : Fin 10, h i) = n)
    (hh : KnownFamilyInt (fun i => (h i : ℤ))) :
    ∃ a b c : ℕ, 8 + 2*(a+b+c) = n ∧
      (h = phaseA a b c ∨ h = phaseB a b c ∨ h = phaseC a b c) :=
  knownFamily_with_width h n hw (knownFamily_nat_of_int h hh)

end MathFleetW11.KaprekarCoverage

/-!
Conditional application of the exact 178-premise arithmetic theorem to Billy
Lubanski's recovered classification leaf. The raw theorem is an explicit
argument, not an axiom; this file proves only the adapter until that argument
has a kernel proof. The parent coverage bridge and mathematical provenance
remain credited to Billy Lubanski, Mapika, and the referenced Cryptokraken974
full proof archive.
-/
namespace MathFleetW11.KaprekarCoverageApplication
open Finset MathFleetW11.KaprekarThresholdAdapter
open MathFleetW11.KaprekarCoverage

set_option maxRecDepth 100000 in
def ClassifyEightRaw : Prop := ∀
    (E0_0 E0_1 E0_2 E0_3 E0_4 E0_5 E0_6 E0_7 : ℤ)
    (E0_8 E0_9 E1_0 E1_1 E1_2 E1_3 E1_4 E1_5 : ℤ)
    (E1_6 E1_7 E1_8 E1_9 E2_0 E2_1 E2_2 E2_3 : ℤ)
    (E2_4 E2_5 E2_6 E2_7 E2_8 E2_9 H0 H1 : ℤ)
    (H2 K0_1 K0_10 K0_2 K0_3 K0_4 K0_5 K0_6 : ℤ)
    (K0_7 K0_8 K0_9 K1_1 K1_10 K1_2 K1_3 K1_4 : ℤ)
    (K1_5 K1_6 K1_7 K1_8 K1_9 K2_1 K2_10 K2_2 : ℤ)
    (K2_3 K2_4 K2_5 K2_6 K2_7 K2_8 K2_9 L0 : ℤ)
    (L1 L2 center0 center1 center2 h0_0 h0_1 h0_2 : ℤ)
    (h0_3 h0_4 h0_5 h0_6 h0_7 h0_8 h0_9 h1_0 : ℤ)
    (h1_1 h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 h1_8 : ℤ)
    (h1_9 h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 h2_6 : ℤ)
    (h2_7 h2_8 h2_9 n : ℤ)
    (c0000 : (n ≥ (0 : ℤ)))
    (c0001 : (h0_0 ≥ (0 : ℤ)))
    (c0002 : (h0_1 ≥ (0 : ℤ)))
    (c0003 : (h0_2 ≥ (0 : ℤ)))
    (c0004 : (h0_3 ≥ (0 : ℤ)))
    (c0005 : (h0_4 ≥ (0 : ℤ)))
    (c0006 : (h0_5 ≥ (0 : ℤ)))
    (c0007 : (h0_6 ≥ (0 : ℤ)))
    (c0008 : (h0_7 ≥ (0 : ℤ)))
    (c0009 : (h0_8 ≥ (0 : ℤ)))
    (c0010 : (h0_9 ≥ (0 : ℤ)))
    (c0011 : ((h0_0 + h0_1 + h0_2 + h0_3 + h0_4 + h0_5 + h0_6 + h0_7 + h0_8 + h0_9) = n))
    (c0012 : (h0_0 ≤ (1 : ℤ)))
    (c0013 : (h1_0 ≥ (0 : ℤ)))
    (c0014 : (h1_1 ≥ (0 : ℤ)))
    (c0015 : (h1_2 ≥ (0 : ℤ)))
    (c0016 : (h1_3 ≥ (0 : ℤ)))
    (c0017 : (h1_4 ≥ (0 : ℤ)))
    (c0018 : (h1_5 ≥ (0 : ℤ)))
    (c0019 : (h1_6 ≥ (0 : ℤ)))
    (c0020 : (h1_7 ≥ (0 : ℤ)))
    (c0021 : (h1_8 ≥ (0 : ℤ)))
    (c0022 : (h1_9 ≥ (0 : ℤ)))
    (c0023 : ((h1_0 + h1_1 + h1_2 + h1_3 + h1_4 + h1_5 + h1_6 + h1_7 + h1_8 + h1_9) = n))
    (c0024 : (h1_0 ≤ (1 : ℤ)))
    (c0025 : (h2_0 ≥ (0 : ℤ)))
    (c0026 : (h2_1 ≥ (0 : ℤ)))
    (c0027 : (h2_2 ≥ (0 : ℤ)))
    (c0028 : (h2_3 ≥ (0 : ℤ)))
    (c0029 : (h2_4 ≥ (0 : ℤ)))
    (c0030 : (h2_5 ≥ (0 : ℤ)))
    (c0031 : (h2_6 ≥ (0 : ℤ)))
    (c0032 : (h2_7 ≥ (0 : ℤ)))
    (c0033 : (h2_8 ≥ (0 : ℤ)))
    (c0034 : (h2_9 ≥ (0 : ℤ)))
    (c0035 : ((h2_0 + h2_1 + h2_2 + h2_3 + h2_4 + h2_5 + h2_6 + h2_7 + h2_8 + h2_9) = n))
    (c0036 : (h2_0 ≤ (1 : ℤ)))
    (c0037 : (K0_1 = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((0 : ℤ) + h0_0)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((0 : ℤ) + h0_0) + h0_1)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((0 : ℤ) + h0_0) + h0_1) + h0_2)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0038 : (K0_2 = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((0 : ℤ) + h0_0) + h0_1)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((0 : ℤ) + h0_0) + h0_1) + h0_2)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0039 : (K0_3 = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((0 : ℤ) + h0_0) + h0_1) + h0_2)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0040 : (K0_4 = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0041 : (K0_5 = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0042 : (K0_6 = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0043 : (K0_7 = (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0044 : (K0_8 = (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0045 : (K0_9 = (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0046 : ((0 : ℤ) = K0_10))
    (c0047 : (E0_0 = (0 : ℤ)))
    (c0048 : (E0_1 = (max (K0_1 - K0_2) (0 : ℤ))))
    (c0049 : (E0_2 = (max (K0_2 - K0_3) (0 : ℤ))))
    (c0050 : (E0_3 = (max (K0_3 - K0_4) (0 : ℤ))))
    (c0051 : (E0_4 = (max (K0_4 - K0_5) (0 : ℤ))))
    (c0052 : (E0_5 = (max (K0_5 - K0_6) (0 : ℤ))))
    (c0053 : (E0_6 = (max (K0_6 - K0_7) (0 : ℤ))))
    (c0054 : (E0_7 = (max (K0_7 - K0_8) (0 : ℤ))))
    (c0055 : (E0_8 = (max (K0_8 - K0_9) (0 : ℤ))))
    (c0056 : (E0_9 = (max (K0_9 - K0_10) (0 : ℤ))))
    (c0057 : (center0 = (max (n - ((2 : ℤ) * (E0_0 + E0_1 + E0_2 + E0_3 + E0_4 + E0_5 + E0_6 + E0_7 + E0_8 + E0_9))) (0 : ℤ))))
    (c0058 : (L0 ≥ (1 : ℤ)))
    (c0059 : (L0 ≤ H0))
    (c0060 : (H0 ≤ (9 : ℤ)))
    (c0061 : (((L0 = (1 : ℤ)) ∧ (E0_1 > (0 : ℤ))) ∨ ((L0 = (2 : ℤ)) ∧ (E0_2 > (0 : ℤ))) ∨ ((L0 = (3 : ℤ)) ∧ (E0_3 > (0 : ℤ))) ∨ ((L0 = (4 : ℤ)) ∧ (E0_4 > (0 : ℤ))) ∨ ((L0 = (5 : ℤ)) ∧ (E0_5 > (0 : ℤ))) ∨ ((L0 = (6 : ℤ)) ∧ (E0_6 > (0 : ℤ))) ∨ ((L0 = (7 : ℤ)) ∧ (E0_7 > (0 : ℤ))) ∨ ((L0 = (8 : ℤ)) ∧ (E0_8 > (0 : ℤ))) ∨ ((L0 = (9 : ℤ)) ∧ (E0_9 > (0 : ℤ)))))
    (c0062 : (((H0 = (1 : ℤ)) ∧ (E0_1 > (0 : ℤ))) ∨ ((H0 = (2 : ℤ)) ∧ (E0_2 > (0 : ℤ))) ∨ ((H0 = (3 : ℤ)) ∧ (E0_3 > (0 : ℤ))) ∨ ((H0 = (4 : ℤ)) ∧ (E0_4 > (0 : ℤ))) ∨ ((H0 = (5 : ℤ)) ∧ (E0_5 > (0 : ℤ))) ∨ ((H0 = (6 : ℤ)) ∧ (E0_6 > (0 : ℤ))) ∨ ((H0 = (7 : ℤ)) ∧ (E0_7 > (0 : ℤ))) ∨ ((H0 = (8 : ℤ)) ∧ (E0_8 > (0 : ℤ))) ∨ ((H0 = (9 : ℤ)) ∧ (E0_9 > (0 : ℤ)))))
    (c0063 : ((E0_1 > (0 : ℤ)) → ((L0 ≤ (1 : ℤ)) ∧ (H0 ≥ (1 : ℤ)))))
    (c0064 : ((E0_2 > (0 : ℤ)) → ((L0 ≤ (2 : ℤ)) ∧ (H0 ≥ (2 : ℤ)))))
    (c0065 : ((E0_3 > (0 : ℤ)) → ((L0 ≤ (3 : ℤ)) ∧ (H0 ≥ (3 : ℤ)))))
    (c0066 : ((E0_4 > (0 : ℤ)) → ((L0 ≤ (4 : ℤ)) ∧ (H0 ≥ (4 : ℤ)))))
    (c0067 : ((E0_5 > (0 : ℤ)) → ((L0 ≤ (5 : ℤ)) ∧ (H0 ≥ (5 : ℤ)))))
    (c0068 : ((E0_6 > (0 : ℤ)) → ((L0 ≤ (6 : ℤ)) ∧ (H0 ≥ (6 : ℤ)))))
    (c0069 : ((E0_7 > (0 : ℤ)) → ((L0 ≤ (7 : ℤ)) ∧ (H0 ≥ (7 : ℤ)))))
    (c0070 : ((E0_8 > (0 : ℤ)) → ((L0 ≤ (8 : ℤ)) ∧ (H0 ≥ (8 : ℤ)))))
    (c0071 : ((E0_9 > (0 : ℤ)) → ((L0 ≤ (9 : ℤ)) ∧ (H0 ≥ (9 : ℤ)))))
    (c0072 : (h1_0 = (((E0_0 + E0_9) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0073 : (h1_1 = (((E0_1 + E0_8) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0074 : (h1_2 = (((E0_2 + E0_7) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0075 : (h1_3 = (((E0_3 + E0_6) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0076 : (h1_4 = (((E0_4 + E0_5) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0077 : (h1_5 = (((E0_5 + E0_4) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0078 : (h1_6 = (((E0_6 + E0_3) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0079 : (h1_7 = (((E0_7 + E0_2) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0080 : (h1_8 = (((E0_8 + E0_1) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0081 : (h1_9 = (((E0_9 + E0_0) + center0) + ((((if (((10 : ℤ) - H0) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0082 : (K1_1 = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((0 : ℤ) + h1_0)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((0 : ℤ) + h1_0) + h1_1)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((0 : ℤ) + h1_0) + h1_1) + h1_2)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0083 : (K1_2 = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((0 : ℤ) + h1_0) + h1_1)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((0 : ℤ) + h1_0) + h1_1) + h1_2)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0084 : (K1_3 = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((0 : ℤ) + h1_0) + h1_1) + h1_2)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0085 : (K1_4 = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0086 : (K1_5 = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0087 : (K1_6 = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0088 : (K1_7 = (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0089 : (K1_8 = (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0090 : (K1_9 = (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0091 : ((0 : ℤ) = K1_10))
    (c0092 : (E1_0 = (0 : ℤ)))
    (c0093 : (E1_1 = (max (K1_1 - K1_2) (0 : ℤ))))
    (c0094 : (E1_2 = (max (K1_2 - K1_3) (0 : ℤ))))
    (c0095 : (E1_3 = (max (K1_3 - K1_4) (0 : ℤ))))
    (c0096 : (E1_4 = (max (K1_4 - K1_5) (0 : ℤ))))
    (c0097 : (E1_5 = (max (K1_5 - K1_6) (0 : ℤ))))
    (c0098 : (E1_6 = (max (K1_6 - K1_7) (0 : ℤ))))
    (c0099 : (E1_7 = (max (K1_7 - K1_8) (0 : ℤ))))
    (c0100 : (E1_8 = (max (K1_8 - K1_9) (0 : ℤ))))
    (c0101 : (E1_9 = (max (K1_9 - K1_10) (0 : ℤ))))
    (c0102 : (center1 = (max (n - ((2 : ℤ) * (E1_0 + E1_1 + E1_2 + E1_3 + E1_4 + E1_5 + E1_6 + E1_7 + E1_8 + E1_9))) (0 : ℤ))))
    (c0103 : (L1 ≥ (1 : ℤ)))
    (c0104 : (L1 ≤ H1))
    (c0105 : (H1 ≤ (9 : ℤ)))
    (c0106 : (((L1 = (1 : ℤ)) ∧ (E1_1 > (0 : ℤ))) ∨ ((L1 = (2 : ℤ)) ∧ (E1_2 > (0 : ℤ))) ∨ ((L1 = (3 : ℤ)) ∧ (E1_3 > (0 : ℤ))) ∨ ((L1 = (4 : ℤ)) ∧ (E1_4 > (0 : ℤ))) ∨ ((L1 = (5 : ℤ)) ∧ (E1_5 > (0 : ℤ))) ∨ ((L1 = (6 : ℤ)) ∧ (E1_6 > (0 : ℤ))) ∨ ((L1 = (7 : ℤ)) ∧ (E1_7 > (0 : ℤ))) ∨ ((L1 = (8 : ℤ)) ∧ (E1_8 > (0 : ℤ))) ∨ ((L1 = (9 : ℤ)) ∧ (E1_9 > (0 : ℤ)))))
    (c0107 : (((H1 = (1 : ℤ)) ∧ (E1_1 > (0 : ℤ))) ∨ ((H1 = (2 : ℤ)) ∧ (E1_2 > (0 : ℤ))) ∨ ((H1 = (3 : ℤ)) ∧ (E1_3 > (0 : ℤ))) ∨ ((H1 = (4 : ℤ)) ∧ (E1_4 > (0 : ℤ))) ∨ ((H1 = (5 : ℤ)) ∧ (E1_5 > (0 : ℤ))) ∨ ((H1 = (6 : ℤ)) ∧ (E1_6 > (0 : ℤ))) ∨ ((H1 = (7 : ℤ)) ∧ (E1_7 > (0 : ℤ))) ∨ ((H1 = (8 : ℤ)) ∧ (E1_8 > (0 : ℤ))) ∨ ((H1 = (9 : ℤ)) ∧ (E1_9 > (0 : ℤ)))))
    (c0108 : ((E1_1 > (0 : ℤ)) → ((L1 ≤ (1 : ℤ)) ∧ (H1 ≥ (1 : ℤ)))))
    (c0109 : ((E1_2 > (0 : ℤ)) → ((L1 ≤ (2 : ℤ)) ∧ (H1 ≥ (2 : ℤ)))))
    (c0110 : ((E1_3 > (0 : ℤ)) → ((L1 ≤ (3 : ℤ)) ∧ (H1 ≥ (3 : ℤ)))))
    (c0111 : ((E1_4 > (0 : ℤ)) → ((L1 ≤ (4 : ℤ)) ∧ (H1 ≥ (4 : ℤ)))))
    (c0112 : ((E1_5 > (0 : ℤ)) → ((L1 ≤ (5 : ℤ)) ∧ (H1 ≥ (5 : ℤ)))))
    (c0113 : ((E1_6 > (0 : ℤ)) → ((L1 ≤ (6 : ℤ)) ∧ (H1 ≥ (6 : ℤ)))))
    (c0114 : ((E1_7 > (0 : ℤ)) → ((L1 ≤ (7 : ℤ)) ∧ (H1 ≥ (7 : ℤ)))))
    (c0115 : ((E1_8 > (0 : ℤ)) → ((L1 ≤ (8 : ℤ)) ∧ (H1 ≥ (8 : ℤ)))))
    (c0116 : ((E1_9 > (0 : ℤ)) → ((L1 ≤ (9 : ℤ)) ∧ (H1 ≥ (9 : ℤ)))))
    (c0117 : (h2_0 = (((E1_0 + E1_9) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0118 : (h2_1 = (((E1_1 + E1_8) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0119 : (h2_2 = (((E1_2 + E1_7) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0120 : (h2_3 = (((E1_3 + E1_6) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0121 : (h2_4 = (((E1_4 + E1_5) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0122 : (h2_5 = (((E1_5 + E1_4) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0123 : (h2_6 = (((E1_6 + E1_3) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0124 : (h2_7 = (((E1_7 + E1_2) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0125 : (h2_8 = (((E1_8 + E1_1) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0126 : (h2_9 = (((E1_9 + E1_0) + center1) + ((((if (((10 : ℤ) - H1) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0127 : (K2_1 = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((0 : ℤ) + h2_0)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((0 : ℤ) + h2_0) + h2_1)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((0 : ℤ) + h2_0) + h2_1) + h2_2)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0128 : (K2_2 = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((0 : ℤ) + h2_0) + h2_1)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((0 : ℤ) + h2_0) + h2_1) + h2_2)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0129 : (K2_3 = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((0 : ℤ) + h2_0) + h2_1) + h2_2)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0130 : (K2_4 = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0131 : (K2_5 = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0132 : (K2_6 = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0133 : (K2_7 = (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0134 : (K2_8 = (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0135 : (K2_9 = (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0136 : ((0 : ℤ) = K2_10))
    (c0137 : (E2_0 = (0 : ℤ)))
    (c0138 : (E2_1 = (max (K2_1 - K2_2) (0 : ℤ))))
    (c0139 : (E2_2 = (max (K2_2 - K2_3) (0 : ℤ))))
    (c0140 : (E2_3 = (max (K2_3 - K2_4) (0 : ℤ))))
    (c0141 : (E2_4 = (max (K2_4 - K2_5) (0 : ℤ))))
    (c0142 : (E2_5 = (max (K2_5 - K2_6) (0 : ℤ))))
    (c0143 : (E2_6 = (max (K2_6 - K2_7) (0 : ℤ))))
    (c0144 : (E2_7 = (max (K2_7 - K2_8) (0 : ℤ))))
    (c0145 : (E2_8 = (max (K2_8 - K2_9) (0 : ℤ))))
    (c0146 : (E2_9 = (max (K2_9 - K2_10) (0 : ℤ))))
    (c0147 : (center2 = (max (n - ((2 : ℤ) * (E2_0 + E2_1 + E2_2 + E2_3 + E2_4 + E2_5 + E2_6 + E2_7 + E2_8 + E2_9))) (0 : ℤ))))
    (c0148 : (L2 ≥ (1 : ℤ)))
    (c0149 : (L2 ≤ H2))
    (c0150 : (H2 ≤ (9 : ℤ)))
    (c0151 : (((L2 = (1 : ℤ)) ∧ (E2_1 > (0 : ℤ))) ∨ ((L2 = (2 : ℤ)) ∧ (E2_2 > (0 : ℤ))) ∨ ((L2 = (3 : ℤ)) ∧ (E2_3 > (0 : ℤ))) ∨ ((L2 = (4 : ℤ)) ∧ (E2_4 > (0 : ℤ))) ∨ ((L2 = (5 : ℤ)) ∧ (E2_5 > (0 : ℤ))) ∨ ((L2 = (6 : ℤ)) ∧ (E2_6 > (0 : ℤ))) ∨ ((L2 = (7 : ℤ)) ∧ (E2_7 > (0 : ℤ))) ∨ ((L2 = (8 : ℤ)) ∧ (E2_8 > (0 : ℤ))) ∨ ((L2 = (9 : ℤ)) ∧ (E2_9 > (0 : ℤ)))))
    (c0152 : (((H2 = (1 : ℤ)) ∧ (E2_1 > (0 : ℤ))) ∨ ((H2 = (2 : ℤ)) ∧ (E2_2 > (0 : ℤ))) ∨ ((H2 = (3 : ℤ)) ∧ (E2_3 > (0 : ℤ))) ∨ ((H2 = (4 : ℤ)) ∧ (E2_4 > (0 : ℤ))) ∨ ((H2 = (5 : ℤ)) ∧ (E2_5 > (0 : ℤ))) ∨ ((H2 = (6 : ℤ)) ∧ (E2_6 > (0 : ℤ))) ∨ ((H2 = (7 : ℤ)) ∧ (E2_7 > (0 : ℤ))) ∨ ((H2 = (8 : ℤ)) ∧ (E2_8 > (0 : ℤ))) ∨ ((H2 = (9 : ℤ)) ∧ (E2_9 > (0 : ℤ)))))
    (c0153 : ((E2_1 > (0 : ℤ)) → ((L2 ≤ (1 : ℤ)) ∧ (H2 ≥ (1 : ℤ)))))
    (c0154 : ((E2_2 > (0 : ℤ)) → ((L2 ≤ (2 : ℤ)) ∧ (H2 ≥ (2 : ℤ)))))
    (c0155 : ((E2_3 > (0 : ℤ)) → ((L2 ≤ (3 : ℤ)) ∧ (H2 ≥ (3 : ℤ)))))
    (c0156 : ((E2_4 > (0 : ℤ)) → ((L2 ≤ (4 : ℤ)) ∧ (H2 ≥ (4 : ℤ)))))
    (c0157 : ((E2_5 > (0 : ℤ)) → ((L2 ≤ (5 : ℤ)) ∧ (H2 ≥ (5 : ℤ)))))
    (c0158 : ((E2_6 > (0 : ℤ)) → ((L2 ≤ (6 : ℤ)) ∧ (H2 ≥ (6 : ℤ)))))
    (c0159 : ((E2_7 > (0 : ℤ)) → ((L2 ≤ (7 : ℤ)) ∧ (H2 ≥ (7 : ℤ)))))
    (c0160 : ((E2_8 > (0 : ℤ)) → ((L2 ≤ (8 : ℤ)) ∧ (H2 ≥ (8 : ℤ)))))
    (c0161 : ((E2_9 > (0 : ℤ)) → ((L2 ≤ (9 : ℤ)) ∧ (H2 ≥ (9 : ℤ)))))
    (c0162 : (h0_0 = (((E2_0 + E2_9) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0163 : (h0_1 = (((E2_1 + E2_8) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0164 : (h0_2 = (((E2_2 + E2_7) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0165 : (h0_3 = (((E2_3 + E2_6) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0166 : (h0_4 = (((E2_4 + E2_5) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0167 : (h0_5 = (((E2_5 + E2_4) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0168 : (h0_6 = (((E2_6 + E2_3) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0169 : (h0_7 = (((E2_7 + E2_2) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0170 : (h0_8 = (((E2_8 + E2_1) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0171 : (h0_9 = (((E2_9 + E2_0) + center2) + ((((if (((10 : ℤ) - H2) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0172 : ((((h1_0 ≠ h0_0)) ∧ True) ∨ (((h1_1 ≠ h0_1)) ∧ True) ∨ (((h1_2 ≠ h0_2)) ∧ True) ∨ (((h1_3 ≠ h0_3)) ∧ True) ∨ (((h1_4 ≠ h0_4)) ∧ True) ∨ (((h1_5 ≠ h0_5)) ∧ True) ∨ (((h1_6 ≠ h0_6)) ∧ True) ∨ (((h1_7 ≠ h0_7)) ∧ True) ∨ (((h1_8 ≠ h0_8)) ∧ True) ∨ (((h1_9 ≠ h0_9)) ∧ True)))
    (c0173 : ((((h0_1 ≠ h0_8)) ∧ True) ∨ (((h0_2 ≠ h0_7)) ∧ True) ∨ (((h0_3 ≠ h0_6)) ∧ True) ∨ (((h0_4 ≠ h0_5)) ∧ True)))
    (c0174 : (h0_9 = (0 : ℤ)))
    (c0175 : (h1_9 = (0 : ℤ)))
    (c0176 : (h2_9 = (0 : ℤ)))
    (c0177 : (¬ (((h0_0 = (1 : ℤ)) ∧ (h0_2 = (0 : ℤ)) ∧ (h0_7 = (0 : ℤ)) ∧ (h0_9 = (0 : ℤ)) ∧ (h0_3 ≥ (1 : ℤ)) ∧ (h0_4 ≥ (2 : ℤ)) ∧ (h0_5 = (h0_4 - (1 : ℤ))) ∧ (h0_6 = (h0_3 + (1 : ℤ))) ∧ (h0_8 = (h0_1 + (1 : ℤ)))) ∨ ((h0_0 = (1 : ℤ)) ∧ (h0_4 = (0 : ℤ)) ∧ (h0_5 = (0 : ℤ)) ∧ (h0_9 = (0 : ℤ)) ∧ (h0_2 ≥ (2 : ℤ)) ∧ (h0_3 ≥ (1 : ℤ)) ∧ (h0_6 = h0_3) ∧ (h0_7 = (h0_2 - (1 : ℤ))) ∧ (h0_8 = (h0_1 + (2 : ℤ)))) ∨ ((h0_0 = (0 : ℤ)) ∧ (h0_1 = (0 : ℤ)) ∧ (h0_8 = (1 : ℤ)) ∧ (h0_9 = (0 : ℤ)) ∧ (h0_2 ≥ (2 : ℤ)) ∧ (h0_3 ≥ (1 : ℤ)) ∧ (h0_4 ≥ (1 : ℤ)) ∧ (h0_5 = h0_4) ∧ (h0_6 = (h0_3 + (1 : ℤ))) ∧ (h0_7 = (h0_2 - (2 : ℤ)))))))
    , False

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem classify_of_raw (raw : ClassifyEightRaw) (n : ℕ) (h k l : Fin 10 → ℕ)
    (wh : (∑ j, h j)=n) (wk : (∑ j, k j)=n) (wl : (∑ j, l j)=n)
    (zh : h 0≤1) (zk : k 0≤1) (zl : l 0≤1)
    (ehk : Edge n h k) (ekl : Edge n k l) (elh : Edge n l h)
    (ne : k≠h) (ub : ¬(h 1=h 8 ∧ h 2=h 7 ∧ h 3=h 6 ∧ h 4=h 5))
    (nh : h 9=0) (nk : k 9=0) (nl : l 9=0) : ∃ a b c : ℕ,
      h=![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0] ∨
      h=![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0] ∨
      h=![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0] := by
  classical
  obtain ⟨L0,H0,lo0,hi0,supp0,out0⟩ := ehk
  obtain ⟨L1,H1,lo1,hi1,supp1,out1⟩ := ekl
  obtain ⟨L2,H2,lo2,hi2,supp2,out2⟩ := elh
  have p0 := phase_facts n h k L0 H0 wh lo0 hi0 supp0 out0
  have p1 := phase_facts n k l L1 H1 wk lo1 hi1 supp1 out1
  have p2 := phase_facts n l h L2 H2 wl lo2 hi2 supp2 out2
  apply knownFamily_witness h
  apply knownFamily_nat_of_int h
  by_contra nf
  have w0nat : h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9=n := by
    simpa [Fin.sum_univ_succ, add_assoc] using wh
  have w0int : (h 0 : ℤ) + (h 1 : ℤ) + (h 2 : ℤ) + (h 3 : ℤ) + (h 4 : ℤ) + (h 5 : ℤ) + (h 6 : ℤ) + (h 7 : ℤ) + (h 8 : ℤ) + (h 9 : ℤ)=(n : ℤ) := by exact_mod_cast w0nat
  have w1nat : k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 + k 8 + k 9=n := by
    simpa [Fin.sum_univ_succ, add_assoc] using wk
  have w1int : (k 0 : ℤ) + (k 1 : ℤ) + (k 2 : ℤ) + (k 3 : ℤ) + (k 4 : ℤ) + (k 5 : ℤ) + (k 6 : ℤ) + (k 7 : ℤ) + (k 8 : ℤ) + (k 9 : ℤ)=(n : ℤ) := by exact_mod_cast w1nat
  have w2nat : l 0 + l 1 + l 2 + l 3 + l 4 + l 5 + l 6 + l 7 + l 8 + l 9=n := by
    simpa [Fin.sum_univ_succ, add_assoc] using wl
  have w2int : (l 0 : ℤ) + (l 1 : ℤ) + (l 2 : ℤ) + (l 3 : ℤ) + (l 4 : ℤ) + (l 5 : ℤ) + (l 6 : ℤ) + (l 7 : ℤ) + (l 8 : ℤ) + (l 9 : ℤ)=(n : ℤ) := by exact_mod_cast w2nat
  have neInt : (((((k 0 : ℤ) ≠ (h 0 : ℤ))) ∧ True) ∨ ((((k 1 : ℤ) ≠ (h 1 : ℤ))) ∧ True) ∨ ((((k 2 : ℤ) ≠ (h 2 : ℤ))) ∧ True) ∨ ((((k 3 : ℤ) ≠ (h 3 : ℤ))) ∧ True) ∨ ((((k 4 : ℤ) ≠ (h 4 : ℤ))) ∧ True) ∨ ((((k 5 : ℤ) ≠ (h 5 : ℤ))) ∧ True) ∨ ((((k 6 : ℤ) ≠ (h 6 : ℤ))) ∧ True) ∨ ((((k 7 : ℤ) ≠ (h 7 : ℤ))) ∧ True) ∨ ((((k 8 : ℤ) ≠ (h 8 : ℤ))) ∧ True) ∨ ((((k 9 : ℤ) ≠ (h 9 : ℤ))) ∧ True)) := by
    by_contra heq
    simp only [and_true, not_or, not_not] at heq
    rcases heq with ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩
    apply ne
    funext i
    fin_cases i
    · change k 0=h 0; exact_mod_cast e0
    · change k 1=h 1; exact_mod_cast e1
    · change k 2=h 2; exact_mod_cast e2
    · change k 3=h 3; exact_mod_cast e3
    · change k 4=h 4; exact_mod_cast e4
    · change k 5=h 5; exact_mod_cast e5
    · change k 6=h 6; exact_mod_cast e6
    · change k 7=h 7; exact_mod_cast e7
    · change k 8=h 8; exact_mod_cast e8
    · change k 9=h 9; exact_mod_cast e9
  have ubInt : (((((h 1 : ℤ) ≠ (h 8 : ℤ))) ∧ True) ∨ ((((h 2 : ℤ) ≠ (h 7 : ℤ))) ∧ True) ∨ ((((h 3 : ℤ) ≠ (h 6 : ℤ))) ∧ True) ∨ ((((h 4 : ℤ) ≠ (h 5 : ℤ))) ∧ True)) := by
    by_contra heq
    simp only [and_true, not_or, not_not] at heq
    rcases heq with ⟨e1,e2,e3,e4⟩
    apply ub
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2,
      by exact_mod_cast e3, by exact_mod_cast e4⟩
  have nfInt : (¬ ((((h 0 : ℤ) = (1 : ℤ)) ∧ ((h 2 : ℤ) = (0 : ℤ)) ∧ ((h 7 : ℤ) = (0 : ℤ)) ∧ ((h 9 : ℤ) = (0 : ℤ)) ∧ ((h 3 : ℤ) ≥ (1 : ℤ)) ∧ ((h 4 : ℤ) ≥ (2 : ℤ)) ∧ ((h 5 : ℤ) = ((h 4 : ℤ) - (1 : ℤ))) ∧ ((h 6 : ℤ) = ((h 3 : ℤ) + (1 : ℤ))) ∧ ((h 8 : ℤ) = ((h 1 : ℤ) + (1 : ℤ)))) ∨ (((h 0 : ℤ) = (1 : ℤ)) ∧ ((h 4 : ℤ) = (0 : ℤ)) ∧ ((h 5 : ℤ) = (0 : ℤ)) ∧ ((h 9 : ℤ) = (0 : ℤ)) ∧ ((h 2 : ℤ) ≥ (2 : ℤ)) ∧ ((h 3 : ℤ) ≥ (1 : ℤ)) ∧ ((h 6 : ℤ) = (h 3 : ℤ)) ∧ ((h 7 : ℤ) = ((h 2 : ℤ) - (1 : ℤ))) ∧ ((h 8 : ℤ) = ((h 1 : ℤ) + (2 : ℤ)))) ∨ (((h 0 : ℤ) = (0 : ℤ)) ∧ ((h 1 : ℤ) = (0 : ℤ)) ∧ ((h 8 : ℤ) = (1 : ℤ)) ∧ ((h 9 : ℤ) = (0 : ℤ)) ∧ ((h 2 : ℤ) ≥ (2 : ℤ)) ∧ ((h 3 : ℤ) ≥ (1 : ℤ)) ∧ ((h 4 : ℤ) ≥ (1 : ℤ)) ∧ ((h 5 : ℤ) = (h 4 : ℤ)) ∧ ((h 6 : ℤ) = ((h 3 : ℤ) + (1 : ℤ))) ∧ ((h 7 : ℤ) = ((h 2 : ℤ) - (2 : ℤ)))))) := by
    dsimp only [KnownFamilyInt] at nf
    simpa only [and_assoc] using nf
  exact raw
    (E0_0 := (E h 0 : ℤ))
    (E0_1 := (E h 1 : ℤ))
    (E0_2 := (E h 2 : ℤ))
    (E0_3 := (E h 3 : ℤ))
    (E0_4 := (E h 4 : ℤ))
    (E0_5 := (E h 5 : ℤ))
    (E0_6 := (E h 6 : ℤ))
    (E0_7 := (E h 7 : ℤ))
    (E0_8 := (E h 8 : ℤ))
    (E0_9 := (E h 9 : ℤ))
    (E1_0 := (E k 0 : ℤ))
    (E1_1 := (E k 1 : ℤ))
    (E1_2 := (E k 2 : ℤ))
    (E1_3 := (E k 3 : ℤ))
    (E1_4 := (E k 4 : ℤ))
    (E1_5 := (E k 5 : ℤ))
    (E1_6 := (E k 6 : ℤ))
    (E1_7 := (E k 7 : ℤ))
    (E1_8 := (E k 8 : ℤ))
    (E1_9 := (E k 9 : ℤ))
    (E2_0 := (E l 0 : ℤ))
    (E2_1 := (E l 1 : ℤ))
    (E2_2 := (E l 2 : ℤ))
    (E2_3 := (E l 3 : ℤ))
    (E2_4 := (E l 4 : ℤ))
    (E2_5 := (E l 5 : ℤ))
    (E2_6 := (E l 6 : ℤ))
    (E2_7 := (E l 7 : ℤ))
    (E2_8 := (E l 8 : ℤ))
    (E2_9 := (E l 9 : ℤ))
    (H0 := (H0 : ℤ))
    (H1 := (H1 : ℤ))
    (H2 := (H2 : ℤ))
    (K0_1 := (K h 1 : ℤ))
    (K0_10 := (K h 10 : ℤ))
    (K0_2 := (K h 2 : ℤ))
    (K0_3 := (K h 3 : ℤ))
    (K0_4 := (K h 4 : ℤ))
    (K0_5 := (K h 5 : ℤ))
    (K0_6 := (K h 6 : ℤ))
    (K0_7 := (K h 7 : ℤ))
    (K0_8 := (K h 8 : ℤ))
    (K0_9 := (K h 9 : ℤ))
    (K1_1 := (K k 1 : ℤ))
    (K1_10 := (K k 10 : ℤ))
    (K1_2 := (K k 2 : ℤ))
    (K1_3 := (K k 3 : ℤ))
    (K1_4 := (K k 4 : ℤ))
    (K1_5 := (K k 5 : ℤ))
    (K1_6 := (K k 6 : ℤ))
    (K1_7 := (K k 7 : ℤ))
    (K1_8 := (K k 8 : ℤ))
    (K1_9 := (K k 9 : ℤ))
    (K2_1 := (K l 1 : ℤ))
    (K2_10 := (K l 10 : ℤ))
    (K2_2 := (K l 2 : ℤ))
    (K2_3 := (K l 3 : ℤ))
    (K2_4 := (K l 4 : ℤ))
    (K2_5 := (K l 5 : ℤ))
    (K2_6 := (K l 6 : ℤ))
    (K2_7 := (K l 7 : ℤ))
    (K2_8 := (K l 8 : ℤ))
    (K2_9 := (K l 9 : ℤ))
    (L0 := (L0 : ℤ))
    (L1 := (L1 : ℤ))
    (L2 := (L2 : ℤ))
    (center0 := (Z n h : ℤ))
    (center1 := (Z n k : ℤ))
    (center2 := (Z n l : ℤ))
    (h0_0 := (h 0 : ℤ))
    (h0_1 := (h 1 : ℤ))
    (h0_2 := (h 2 : ℤ))
    (h0_3 := (h 3 : ℤ))
    (h0_4 := (h 4 : ℤ))
    (h0_5 := (h 5 : ℤ))
    (h0_6 := (h 6 : ℤ))
    (h0_7 := (h 7 : ℤ))
    (h0_8 := (h 8 : ℤ))
    (h0_9 := (h 9 : ℤ))
    (h1_0 := (k 0 : ℤ))
    (h1_1 := (k 1 : ℤ))
    (h1_2 := (k 2 : ℤ))
    (h1_3 := (k 3 : ℤ))
    (h1_4 := (k 4 : ℤ))
    (h1_5 := (k 5 : ℤ))
    (h1_6 := (k 6 : ℤ))
    (h1_7 := (k 7 : ℤ))
    (h1_8 := (k 8 : ℤ))
    (h1_9 := (k 9 : ℤ))
    (h2_0 := (l 0 : ℤ))
    (h2_1 := (l 1 : ℤ))
    (h2_2 := (l 2 : ℤ))
    (h2_3 := (l 3 : ℤ))
    (h2_4 := (l 4 : ℤ))
    (h2_5 := (l 5 : ℤ))
    (h2_6 := (l 6 : ℤ))
    (h2_7 := (l 7 : ℤ))
    (h2_8 := (l 8 : ℤ))
    (h2_9 := (l 9 : ℤ))
    (n := (n : ℤ))
    (c0000 := Int.natCast_nonneg n)
    (c0001 := Int.natCast_nonneg (h 0))
    (c0002 := Int.natCast_nonneg (h 1))
    (c0003 := Int.natCast_nonneg (h 2))
    (c0004 := Int.natCast_nonneg (h 3))
    (c0005 := Int.natCast_nonneg (h 4))
    (c0006 := Int.natCast_nonneg (h 5))
    (c0007 := Int.natCast_nonneg (h 6))
    (c0008 := Int.natCast_nonneg (h 7))
    (c0009 := Int.natCast_nonneg (h 8))
    (c0010 := Int.natCast_nonneg (h 9))
    (c0011 := w0int)
    (c0012 := by exact_mod_cast zh)
    (c0013 := Int.natCast_nonneg (k 0))
    (c0014 := Int.natCast_nonneg (k 1))
    (c0015 := Int.natCast_nonneg (k 2))
    (c0016 := Int.natCast_nonneg (k 3))
    (c0017 := Int.natCast_nonneg (k 4))
    (c0018 := Int.natCast_nonneg (k 5))
    (c0019 := Int.natCast_nonneg (k 6))
    (c0020 := Int.natCast_nonneg (k 7))
    (c0021 := Int.natCast_nonneg (k 8))
    (c0022 := Int.natCast_nonneg (k 9))
    (c0023 := w1int)
    (c0024 := by exact_mod_cast zk)
    (c0025 := Int.natCast_nonneg (l 0))
    (c0026 := Int.natCast_nonneg (l 1))
    (c0027 := Int.natCast_nonneg (l 2))
    (c0028 := Int.natCast_nonneg (l 3))
    (c0029 := Int.natCast_nonneg (l 4))
    (c0030 := Int.natCast_nonneg (l 5))
    (c0031 := Int.natCast_nonneg (l 6))
    (c0032 := Int.natCast_nonneg (l 7))
    (c0033 := Int.natCast_nonneg (l 8))
    (c0034 := Int.natCast_nonneg (l 9))
    (c0035 := w2int)
    (c0036 := by exact_mod_cast zl)
    (c0037 := p0.k1)
    (c0038 := p0.k2)
    (c0039 := p0.k3)
    (c0040 := p0.k4)
    (c0041 := p0.k5)
    (c0042 := p0.k6)
    (c0043 := p0.k7)
    (c0044 := p0.k8)
    (c0045 := p0.k9)
    (c0046 := p0.k10)
    (c0047 := p0.e0)
    (c0048 := p0.e1)
    (c0049 := p0.e2)
    (c0050 := p0.e3)
    (c0051 := p0.e4)
    (c0052 := p0.e5)
    (c0053 := p0.e6)
    (c0054 := p0.e7)
    (c0055 := p0.e8)
    (c0056 := p0.e9)
    (c0057 := p0.center)
    (c0058 := p0.lpos)
    (c0059 := p0.l_le_h)
    (c0060 := p0.hbound)
    (c0061 := p0.l_support)
    (c0062 := p0.h_support)
    (c0063 := p0.supp1)
    (c0064 := p0.supp2)
    (c0065 := p0.supp3)
    (c0066 := p0.supp4)
    (c0067 := p0.supp5)
    (c0068 := p0.supp6)
    (c0069 := p0.supp7)
    (c0070 := p0.supp8)
    (c0071 := p0.supp9)
    (c0072 := p0.out0)
    (c0073 := p0.out1)
    (c0074 := p0.out2)
    (c0075 := p0.out3)
    (c0076 := p0.out4)
    (c0077 := p0.out5)
    (c0078 := p0.out6)
    (c0079 := p0.out7)
    (c0080 := p0.out8)
    (c0081 := p0.out9)
    (c0082 := p1.k1)
    (c0083 := p1.k2)
    (c0084 := p1.k3)
    (c0085 := p1.k4)
    (c0086 := p1.k5)
    (c0087 := p1.k6)
    (c0088 := p1.k7)
    (c0089 := p1.k8)
    (c0090 := p1.k9)
    (c0091 := p1.k10)
    (c0092 := p1.e0)
    (c0093 := p1.e1)
    (c0094 := p1.e2)
    (c0095 := p1.e3)
    (c0096 := p1.e4)
    (c0097 := p1.e5)
    (c0098 := p1.e6)
    (c0099 := p1.e7)
    (c0100 := p1.e8)
    (c0101 := p1.e9)
    (c0102 := p1.center)
    (c0103 := p1.lpos)
    (c0104 := p1.l_le_h)
    (c0105 := p1.hbound)
    (c0106 := p1.l_support)
    (c0107 := p1.h_support)
    (c0108 := p1.supp1)
    (c0109 := p1.supp2)
    (c0110 := p1.supp3)
    (c0111 := p1.supp4)
    (c0112 := p1.supp5)
    (c0113 := p1.supp6)
    (c0114 := p1.supp7)
    (c0115 := p1.supp8)
    (c0116 := p1.supp9)
    (c0117 := p1.out0)
    (c0118 := p1.out1)
    (c0119 := p1.out2)
    (c0120 := p1.out3)
    (c0121 := p1.out4)
    (c0122 := p1.out5)
    (c0123 := p1.out6)
    (c0124 := p1.out7)
    (c0125 := p1.out8)
    (c0126 := p1.out9)
    (c0127 := p2.k1)
    (c0128 := p2.k2)
    (c0129 := p2.k3)
    (c0130 := p2.k4)
    (c0131 := p2.k5)
    (c0132 := p2.k6)
    (c0133 := p2.k7)
    (c0134 := p2.k8)
    (c0135 := p2.k9)
    (c0136 := p2.k10)
    (c0137 := p2.e0)
    (c0138 := p2.e1)
    (c0139 := p2.e2)
    (c0140 := p2.e3)
    (c0141 := p2.e4)
    (c0142 := p2.e5)
    (c0143 := p2.e6)
    (c0144 := p2.e7)
    (c0145 := p2.e8)
    (c0146 := p2.e9)
    (c0147 := p2.center)
    (c0148 := p2.lpos)
    (c0149 := p2.l_le_h)
    (c0150 := p2.hbound)
    (c0151 := p2.l_support)
    (c0152 := p2.h_support)
    (c0153 := p2.supp1)
    (c0154 := p2.supp2)
    (c0155 := p2.supp3)
    (c0156 := p2.supp4)
    (c0157 := p2.supp5)
    (c0158 := p2.supp6)
    (c0159 := p2.supp7)
    (c0160 := p2.supp8)
    (c0161 := p2.supp9)
    (c0162 := p2.out0)
    (c0163 := p2.out1)
    (c0164 := p2.out2)
    (c0165 := p2.out3)
    (c0166 := p2.out4)
    (c0167 := p2.out5)
    (c0168 := p2.out6)
    (c0169 := p2.out7)
    (c0170 := p2.out8)
    (c0171 := p2.out9)
    (c0172 := neInt)
    (c0173 := ubInt)
    (c0174 := by exact_mod_cast nh)
    (c0175 := by exact_mod_cast nk)
    (c0176 := by exact_mod_cast nl)
    (c0177 := nfInt)

end MathFleetW11.KaprekarCoverageApplication
