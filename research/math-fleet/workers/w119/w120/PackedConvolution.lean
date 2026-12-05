import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OMA.A093811Packed
open Finset

private def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun z => z.1*z.2 ≤ N

private theorem pairs_fiber {N n : ℕ} (hn : n ∈ Icc 1 N) :
    (pairs N).filter (fun z => z.1*z.2 = n) = n.divisorsAntidiagonal := by
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
  ext ⟨q,d⟩
  simp only [pairs, mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨h, by omega⟩
  · rintro ⟨hm, _⟩
    have pos : 0 < q*d := hm.symm ▸ hn1
    have hq := Nat.pos_of_mul_pos_right pos
    have hd := Nat.pos_of_mul_pos_left pos
    have hqd : q ≤ q*d := by simpa using Nat.mul_le_mul_left q hd
    have hdq : d ≤ q*d := by simpa using Nat.mul_le_mul_right d hq
    exact ⟨⟨⟨⟨hq, by omega⟩, ⟨hd, by omega⟩⟩, by omega⟩, hm⟩

private theorem accumulation (w v : ℕ → ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, w d) * v n) =
    ∑ q ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if q*d ≤ N then w d * v (q*d) else 0 := by
  let f := fun z : ℕ × ℕ => w z.2 * v (z.1*z.2)
  have hm (z : ℕ×ℕ) (hz : z ∈ pairs N) : z.1*z.2 ∈ Icc 1 N := by
    obtain ⟨hp,hN⟩ := mem_filter.mp hz
    obtain ⟨hq,hd⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hq).1 (mem_Icc.mp hd).1, hN⟩
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ z ∈ (pairs N).filter (fun z => z.1*z.2=n), f z := by
      apply sum_congr rfl
      intro n hn
      rw [pairs_fiber hn, sum_mul]
      calc
        _ = ∑ z ∈ n.divisorsAntidiagonal,w z.2 * v n :=
          (Nat.sum_divisorsAntidiagonal' (fun _ j => w j * v n)).symm
        _ = _ := sum_congr rfl fun z hz => by
          dsimp [f]
          rw [(Nat.mem_divisorsAntidiagonal.mp hz).1]
    _ = ∑ z ∈ pairs N, f z := sum_fiberwise_of_maps_to hm f
    _ = _ := by rw [pairs, sum_filter, sum_product]

private theorem trimDiv (lo N q : ℕ) (hq : 0 < q) :
    (Icc lo N).filter (fun d => d*q ≤ N) = Icc lo (N/q) := by
  ext d
  simp only [mem_filter, mem_Icc]
  have hiff := Nat.le_div_iff_mul_le hq (x := d) (y := N)
  have h := Nat.div_le_self N q
  omega

private theorem split_hyperbola_weight (w v : ℕ → ℕ) (N R : ℕ) (hR : R ≤ N)
    (hcross : N < (R+1)*(R+1)) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, w d) * v n) =
      (∑ q ∈ Icc 1 R, ∑ d ∈ Icc 1 (N/q), w d * v (q*d)) +
        ∑ d ∈ Icc 1 R, ∑ q ∈ Icc (R+1) (N/d), w d * v (q*d) := by
  let F := fun q d : ℕ => if q*d ≤ N then w d * v (q*d) else 0
  have hu : Icc 1 R ∪ Icc (R+1) N = Icc 1 N := by ext i; simp; omega
  have hd : Disjoint (Icc 1 R) (Icc (R+1) N) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (mem_Icc.mp h1).2
    have := (mem_Icc.mp h2).1
    omega
  have small (q : ℕ) (hq : 0 < q) : (∑ d ∈ Icc 1 N, F q d) =
      ∑ d ∈ Icc 1 (N/q), w d * v (q*d) := by
    calc
      _ = ∑ d ∈ (Icc 1 N).filter (fun d => d*q ≤ N), w d * v (q*d) := by
        rw [sum_filter]; apply sum_congr rfl; intro d _; simp only [F, Nat.mul_comm d q]
      _ = _ := by rw [trimDiv 1 N q hq]
  have large (d : ℕ) (hd' : 0 < d) : (∑ q ∈ Icc (R+1) N, F q d) =
      ∑ q ∈ Icc (R+1) (N/d), w d * v (q*d) := by
    rw [← trimDiv (R+1) N d hd', sum_filter]
  rw [accumulation w v N]
  change (∑ q ∈ Icc 1 N, ∑ d ∈ Icc 1 N, F q d) = _
  calc
    _ = (∑ q ∈ Icc 1 R, ∑ d ∈ Icc 1 N, F q d) +
        ∑ q ∈ Icc (R+1) N, ∑ d ∈ Icc 1 N, F q d := by
      rw [← sum_union hd, hu]
    _ = _ := by
      congr 1
      · exact sum_congr rfl fun q hq => small q (mem_Icc.mp hq).1
      · rw [sum_comm]
        calc
          _ = ∑ d ∈ Icc 1 N, ∑ q ∈ Icc (R+1) (N/d), w d * v (q*d) :=
            sum_congr rfl fun d hd' => large d (mem_Icc.mp hd').1
          _ = _ := by
            symm
            apply sum_subset
            · exact fun d h => mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hR⟩
            · intro d hN hn
              have hlo := (mem_Icc.mp hN).1
              have hbig : R+1 ≤ d := by
                have hno : ¬ (1 ≤ d ∧ d ≤ R) := fun h => hn (mem_Icc.mpr h)
                omega
              have low := Nat.mul_le_mul_left (R+1) hbig
              have hdiv : N/d < R+1 :=
                (Nat.div_lt_iff_lt_mul hlo).mpr (hcross.trans_le low)
              rw [Icc_eq_empty_of_lt hdiv, sum_empty]

private theorem split_hyperbola (w : ℕ → ℕ) (B N R : ℕ) (hR : R ≤ N)
    (hcross : N < (R+1)*(R+1)) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, w d) * B^n) =
      (∑ q ∈ Icc 1 R, ∑ d ∈ Icc 1 (N/q), w d * B^(q*d)) +
        ∑ d ∈ Icc 1 R, ∑ q ∈ Icc (R+1) (N/d), w d * B^(q*d) :=
  split_hyperbola_weight w (fun n => B^n) N R hR hcross

end OMA.A093811Packed
