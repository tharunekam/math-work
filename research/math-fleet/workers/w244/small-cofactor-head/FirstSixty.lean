namespace OMA.A093811Tail
open Finset

-- The general decimal-prefix Finset bridge is from the W119/W156 research
-- extension at math-work commit d6cc97e4fd5fcc0e9823e606a417bf6f2f323d8b.
/-- Bound a divisor sum by all cofactors below M, retaining their common
decimal prefix. This holds for any number of discarded digits t. -/
theorem prefixHeadAny (n t M : ℕ) :
    (∑ q∈n.divisors.filter (·<M),weight (n/q)) ≤
      9^t * (∑ q∈Icc 1 (M-1),weight ((n/10^t)/q)) := by
  have sub : n.divisors.filter (·<M) ⊆ Icc 1 (M-1) := by
    intro q hq
    obtain ⟨hm,hb⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,by omega⟩
  rw [Finset.mul_sum]
  refine (sum_le_sum (g:=fun q => 9^t*weight ((n/10^t)/q)) ?_).trans
    (sum_le_sum_of_subset sub)
  intro q _
  have eq : (n/q)/10^t = (n/10^t)/q := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm q,←Nat.div_div_eq_div_mul]
  simpa only [eq] using prefix_weight t (n/q)

/-- The H4 inequality throughout the first six two-digit mantissa classes.
This consequence uses the actual H4 target normalization and every natural K ≥ 18. -/
theorem h4_prefix_100_159 {K n : ℕ} (hK : 18 ≤ K)
    (hfloor : 10^(K-1) ≤ n) (htop : n < 10^K-2)
    (hlo : 100 ≤ n/10^(K-3)) (hhi : n/10^(K-3) < 160) :
    3000*(∑ q ∈ n.divisors.filter (fun q => q < 10^9), weight (n/q)) +
      3*81*9^K ≤ 4000*9^K := by
  let z := n/10^(K-3)
  let y := n/10^(K-2)
  let H := ∑ q ∈ Icc 1 99, digitP 3 (z/q)
  let S : ℕ := (45^2*9^3)*9^8
  let low := ∑ q ∈ n.divisors.filter (fun q => q < 100), weight (n/q)
  let mid := ∑ i ∈ range 7, ∑ v ∈ cofactorGroup n (2+i) 10 100, weight v
  have hp10 : (10:ℕ)^(K-3)*10 = 10^(K-2) := by
    rw [←Nat.pow_succ,show (K-3).succ=K-2 by omega]
  have hz : z/10 = y := by
    dsimp only [z,y]
    rw [Nat.div_div_eq_div_mul,hp10]
  have hzlo : 100 ≤ z := hlo
  have hzhi : z < 160 := hhi
  let k : Fin 60 := ⟨z-100, by omega⟩
  have hk : 100+k.val=z := by dsimp only [k]; omega
  have finite := h4_first_sixty_rows k
  dsimp only at finite
  rw [hk,hz] at finite
  have cap : 3000*(H*S+decadeNumerator y*29405275*9^3) ≤ 3757*9^3*S := by
    simpa only [H,S,Nat.mul_assoc] using finite
  have head := prefixHeadAny n (K-3) 100
  have same : (∑ q ∈ Icc 1 99, weight (z/q)) = H := by
    apply sum_congr rfl
    intro q _
    have bound := Nat.div_le_self z q
    exact (digitP_weight 3 (z/q) (by change z/q<1000; omega)).symm
  change low ≤ 9^(K-3)*(∑ q ∈ Icc 1 99, weight (z/q)) at head
  rw [same] at head
  obtain ⟨hyl,hyu,hnlo,hnhi⟩ := leading_bin (by omega : 2≤K) hfloor (by omega : n<10^K)
  have middle : S*mid ≤ (9^K*decadeNumerator y)*29405275 :=
    h4_middle_bound hK hyl hyu hnlo hnhi
  have hp9 : (9:ℕ)^K=9^(K-3)*9^3 := by
    rw [←Nat.pow_add,show K-3+3=K by omega]
  have combined : (3000*(low+mid))*S ≤ (3757*9^K)*S := calc
    _ = 3000*(low*S+S*mid) := by ring
    _ ≤ 3000*((9^(K-3)*H)*S+(9^K*decadeNumerator y)*29405275) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right S head) middle)
    _ = 9^(K-3)*(3000*(H*S+decadeNumerator y*29405275*9^3)) := by rw [hp9]; ring
    _ ≤ 9^(K-3)*(3757*9^3*S) := Nat.mul_le_mul_left _ cap
    _ = _ := by rw [hp9]; ring
  have total := Nat.le_of_mul_le_mul_right combined (by decide : 0<S)
  have cover := cofactor_head_partition n 2 (by decide) (by decide)
  change (∑ q ∈ n.divisors.filter (fun q => q<10^9), weight (n/q)) = low+mid at cover
  rw [cover]
  omega

end OMA.A093811Tail
