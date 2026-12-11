import Mathlib

namespace Erdos552
open scoped BigOperators

theorem odd_rank_small_five (x y : ℤ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hs : 2*(x+y) ≤ 9) : x=2 ∧ y=2 := by omega

theorem odd_rank_small_seven (y t : ℤ) (hy : 0 ≤ y) (hy' : y ≤ 8)
    (ht : 2*t=24-y) (hcap : t ≤ 8) : y=8 ∧ t=8 := by omega

theorem odd_rank_small_diag {ι : Type*} [Fintype ι] (q : ι → ℤ) (v : ι)
    (hs : (∑ i, q i)=2) (hn : (∑ i, q i^2) ≤ 6)
    (hneg : q v ≤ 0) (heven : q v % 2=0) : q v=0 := by
  classical
  have hp : ∀ i, 0 ≤ q i^2-q i := by
    intro i
    rcases le_or_gt 1 (q i) with h | h
    · nlinarith [mul_nonneg (show 0 ≤ q i by omega) (show 0 ≤ q i-1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ -q i by omega) (show 0 ≤ 1-q i by omega)]
  have hx : (∑ i, (q i^2-q i)) ≤ 4 := by
    rw [Finset.sum_sub_distrib, hs]
    linarith
  have hv : q v^2-q v ≤ ∑ i, (q i^2-q i) :=
    Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ v)
  by_contra h
  have hle : q v ≤ -2 := by omega
  have hprod := mul_nonneg (show 0 ≤ -q v-2 by omega) (show 0 ≤ 1-q v by omega)
  nlinarith only [hx,hv,hprod,hle]

theorem odd_rank_small_cross_norm {ι : Type*} [Fintype ι] (q : ι → ℤ)
    (hs : (∑ i,q i) = -2) : 2 ≤ ∑ i,q i^2 := by
  have hp : ∀ i, 0 ≤ q i^2+q i := by
    intro i
    rcases le_or_gt 0 (q i) with h | h
    · nlinarith [mul_nonneg h (show 0 ≤ q i+1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ -q i by omega) (show 0 ≤ -q i-1 by omega)]
  have h : 0 ≤ ∑ i,(q i^2+q i) := Finset.sum_nonneg (fun i _ => hp i)
  rw [Finset.sum_add_distrib,hs] at h
  linarith

theorem odd_rank_small_trace_equality (x y : ℤ) (hx : -12 ≤ x)
    (hy : y ≤ 36) (h : x-y = -48) : x= -12 ∧ y=36 := by omega

theorem odd_rank_small_negative_square {ι : Type*} [Fintype ι]
    (B : ι → ι → ℝ) (u v : ι → ℝ)
    (hu : (∑ i : ι, u i^2)=26)
    (hv : (∑ i : ι, v i^2)=26)
    (huv : (∑ i : ι,u i*v i)=16)
    (hz : (∑ i : ι, (u i - v i)) = 0)
    (hsym : ∀ i j, B i j=B j i)
    (hact : ∀ i : ι,
      Finset.univ.sum (fun j : ι => B i j * Finset.univ.sum (fun k : ι => B j k * (u k - v k))) =
      7 * (u i - v i) + Finset.univ.sum (fun k : ι => u k - v k) +
      u i * Finset.univ.sum (fun k : ι => v k * (u k - v k)) +
      v i * Finset.univ.sum (fun k : ι => u k * (u k - v k))) : False := by
  classical
  have hU : (∑ i : ι,u i*(u i-v i))=10 := by
    calc
      _ = ∑ i : ι,(u i^2-u i*v i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,hu,huv]; norm_num
  have hV : (∑ i : ι,v i*(u i-v i))= -10 := by
    calc
      _ = ∑ i : ι,(u i*v i-v i^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,huv,hv]; norm_num
  have hnorm : (∑ i : ι,(u i-v i)^2)=20 := by
    calc
      _ = ∑ i : ι,(u i*(u i-v i)-v i*(u i-v i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,hU,hV]; norm_num
  let w : ι→ℝ := fun j=>∑ k : ι,B j k*(u k-v k)
  have ha : ∀ i, (∑ j : ι,B i j*w j)= -3*(u i-v i) := by
    intro i
    change (∑ j : ι, B i j*(∑ k : ι, B j k*(u k-v k)))=_
    rw [hact i,hz,hU,hV]
    ring
  have henergy : (∑ i : ι,(u i-v i)*(∑ j : ι,B i j*w j)) = ∑ j : ι,w j^2 := by
    calc
      _ = ∑ i : ι,∑ j : ι,(u i-v i)*B i j*w j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ j : ι,∑ i : ι,(u i-v i)*B i j*w j := by rw [Finset.sum_comm]
      _ = ∑ j : ι,w j^2 := by
        apply Finset.sum_congr rfl
        intro j _
        calc
          _ = (∑ i : ι,B j i*(u i-v i))*w j := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            rw [hsym i j]
            ring
          _ = _ := by change w j*w j = w j^2; ring
  have hnegative : (∑ i : ι,(u i-v i)*(∑ j : ι,B i j*w j)) = -60 := by
    calc
      _ = ∑ i : ι, (-3)*(u i-v i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ha i]
        ring
      _ = _ := by rw [←Finset.mul_sum,hnorm]; norm_num
  have hpos : 0≤∑ j : ι,w j^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  linarith only [henergy,hnegative,hpos]

end Erdos552

#print axioms Erdos552.odd_rank_small_five
#print axioms Erdos552.odd_rank_small_seven
#print axioms Erdos552.odd_rank_small_diag
#print axioms Erdos552.odd_rank_small_cross_norm
#print axioms Erdos552.odd_rank_small_trace_equality
#print axioms Erdos552.odd_rank_small_negative_square
