import W96PeakEndpointCounts

/-! # A lower bound for the integer lower-endpoint statistic

Positive normalized dyadic mark counts force a positive normalized sum of the
square-root weights of represented pairs. This direction uses only populations
and the ordering of the marks. Sidonicity is needed when reading the pairs as
distinct positive gap labels. -/

namespace W96PeakEndpointCounts

open Finset

private theorem endpoint_pow_sum (b k : ℕ) :
    (∑ i ∈ range k, (2 : ℕ)^(b+i)) ≤ 2^(b+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_succ, pow_succ]
    omega

private theorem endpoint_layer_cap (b W k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (ok : ∀ i ∈ range k, P i → 2^(b+i+1) ≤ W) :
    (∑ i ∈ range k, if P i then (2 : ℕ)^(b+i) else 0) ≤ W := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    by_cases hp : P k
    · rw [if_pos hp]
      have prev : (∑ i ∈ range k, if P i then (2 : ℕ)^(b+i) else 0) ≤ 2^(b+k) :=
        (sum_le_sum (fun i _ => by split <;> omega)).trans (endpoint_pow_sum b k)
      have top := ok k (mem_range.mpr (by omega)) hp
      rw [pow_succ] at top
      omega
    · rw [if_neg hp, add_zero]
      exact ih (fun i hi => ok i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))))

private theorem endpoint_square_root {a b : ℕ} (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! bad
  have bound := Nat.pow_le_pow_left (Nat.succ_le_of_lt bad) 2
  nlinarith only [h,bound]

private theorem endpoint_power_growth (k : ℕ) : 16*k ≤ 2^(4*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k=0
    · subst k
      decide
    · rw [show 4*(k+1)=4*k+4 by omega, pow_add]
      norm_num only [Nat.reducePow]
      omega

private theorem endpoint_weight_layer {k i x : ℕ} (hi : i < k)
    (hx : x ≤ 2^(2*(2*k-i))) :
    2^(6*k+i+1) ≤ weight (2^(16*k+4)) x := by
  apply Nat.le_sqrt'.mpr
  apply (Nat.le_div_iff_mul_le (by omega : 0 < x+1)).mpr
  have hp : 0 < (2 : ℕ)^(2*(2*k-i)) := by positivity
  have bound : x+1 ≤ 2^(2*(2*k-i)+1) := by rw [pow_succ]; omega
  calc
    (2^(6*k+i+1))^2 * (x+1) ≤ (2^(6*k+i+1))^2 * 2^(2*(2*k-i)+1) :=
      Nat.mul_le_mul_left _ bound
    _ = 2^((6*k+i+1)*2+(2*(2*k-i)+1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2^(16*k+4) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem endpoint_all_layers (A : Set ℕ) (k : ℕ) :
    (∑ i ∈ range k, 2^(6*k+i) * (marks A (2^(2*(2*k-i)))).card) ≤
      ∑ x ∈ marks A (2^(4*k)), weight (2^(16*k+4)) x := by
  classical
  let E := marks A (2^(4*k))
  let B := fun i => marks A (2^(2*(2*k-i)))
  let v (i x : ℕ) := if x ∈ B i then (2 : ℕ)^(6*k+i) else 0
  have row (i : ℕ) : (∑ x ∈ E, v i x) = 2^(6*k+i)*(B i).card := by
    have sub : B i ⊆ E := marks_mono A (Nat.pow_le_pow_right (by decide) (by omega))
    have filt : E.filter (· ∈ B i) = B i := by
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨sub hx,hx⟩⟩
    calc
      _ = ∑ x ∈ E.filter (· ∈ B i), (2 : ℕ)^(6*k+i) := by rw [sum_filter]
      _ = _ := by rw [filt]; simp [Nat.mul_comm]
  calc
    _ = ∑ i ∈ range k, ∑ x ∈ E, v i x := sum_congr rfl (fun i _ => (row i).symm)
    _ = ∑ x ∈ E, ∑ i ∈ range k, v i x := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      apply endpoint_layer_cap (6*k) (weight (2^(16*k+4)) x) k (fun i => x ∈ B i)
      intro i hi hx
      exact endpoint_weight_layer (mem_range.mp hi) (mem_marks.mp hx).2

private theorem endpoint_tail_half (A : Set ℕ) {d k : ℕ} (hk : 0 < k) (hd : d ≤ k)
    (dense : 2^(16*k) ≤ d*(16*k)*(marks A (2^(16*k))).card^2) :
    2*(marks A (2^(4*k))).card ≤ (marks A (2^(16*k))).card := by
  classical
  let V : ℕ := 2^(4*k)
  let M := (marks A (2^(16*k))).card
  have pop : (marks A V).card ≤ V+1 := by
    simpa only [card_range] using card_le_card (filter_subset (· ∈ A) (range (V+1)))
  have scale := endpoint_power_growth k
  change 16*k ≤ V at scale
  have hv : 0 < V := by dsimp [V]; positivity
  have root : V^2 ≤ 4*k*M := by
    apply endpoint_square_root
    calc
      (V^2)^2 = 2^(16*k) := by dsimp [V]; rw [← pow_mul, ← pow_mul]; congr 1 <;> omega
      _ ≤ d*(16*k)*M^2 := dense
      _ = d*((16*k)*M^2) := by ring
      _ ≤ k*((16*k)*M^2) := Nat.mul_le_mul_right _ hd
      _ = (4*k*M)^2 := by ring
  change 2*(marks A V).card ≤ M
  by_contra! bad
  have small : M ≤ 3*V := by omega
  have contrad : 4*k*M < V^2 := calc
    _ ≤ 4*k*(3*V) := Nat.mul_le_mul_left _ small
    _ = (12*k)*V := by ring
    _ < V*V := Nat.mul_lt_mul_of_pos_right (by omega) hv
    _ = V^2 := by ring
  omega

/-- One explicit power-of-two estimate. All constants are independent of the set. -/
theorem weighted_dyadic_lower (A : Set ℕ) {d J k : ℕ}
    (dense : ∀ j ≥ J, 2^j ≤ d*j*(marks A (2^j)).card^2)
    (hk : 0 < k) (hd : d ≤ k) (hJ : J ≤ k) :
    2^(16*k+4) ≤ 512*d*weighted A (2^(16*k+4)) := by
  classical
  let C (j : ℕ) := (marks A (2^j)).card
  let M := C (16*k)
  let N : ℕ := 2^(16*k+4)
  let f (i : ℕ) := 2^(6*k+i)*C (2*(2*k-i))
  have big : 2^(16*k) ≤ d*(16*k)*M^2 := dense (16*k) (by omega)
  have one (i : ℕ) (hi : i ∈ range k) :
      2^(16*k) ≤ 16*d*k*M*f i := by
    have hik := mem_range.mp hi
    let u := 2*k-i
    have ulo : k ≤ u := by dsimp [u]; omega
    have uhi : u ≤ 2*k := Nat.sub_le _ _
    have little : 2^(2*u) ≤ 16*d*k*(C (2*u))^2 := calc
      _ ≤ d*(2*u)*(C (2*u))^2 := dense (2*u) (by omega)
      _ ≤ d*(16*k)*(C (2*u))^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
    have root : 2^(8*k+u) ≤ 16*d*k*M*C (2*u) := by
      apply endpoint_square_root
      calc
        (2^(8*k+u))^2 = 2^(16*k)*2^(2*u) := by rw [← pow_mul, ← pow_add]; congr 1 <;> omega
        _ ≤ (d*(16*k)*M^2)*(16*d*k*(C (2*u))^2) := Nat.mul_le_mul big little
        _ = _ := by ring
    calc
      _ = 2^(8*k+u)*2^(6*k+i) := by rw [← pow_add]; congr 1 <;> dsimp [u] <;> omega
      _ ≤ (16*d*k*M*C (2*u))*2^(6*k+i) := Nat.mul_le_mul_right _ root
      _ = _ := by dsimp [f,u]; ring
  have summed := sum_le_sum one
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at summed
  have half := endpoint_tail_half A hk hd big
  have upto : C (16*k) ≤ (marks A N).card := card_le_card
    (marks_mono A (Nat.pow_le_pow_right (by decide) (by omega)))
  change 2*C (4*k) ≤ M at half
  let late := (marks A N).card - C (4*k)
  have rem : M ≤ 2*late := by
    change M ≤ 2*((marks A N).card-C (4*k))
    change M ≤ (marks A N).card at upto
    omega
  have b := (weighted_sandwich (A:=A) (X:=2^(4*k)) (N:=N)
    (Nat.pow_le_pow_right (by decide) (by omega))).1
  have payments : M*(∑ i ∈ range k, f i) ≤ 2*weighted A N := calc
    _ ≤ (2*late)*(∑ x ∈ marks A (2^(4*k)), weight N x) :=
      Nat.mul_le_mul rem (endpoint_all_layers A k)
    _ = 2*(late*(∑ x ∈ marks A (2^(4*k)), weight N x)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 b
  have scaled : k * 2^(16*k) ≤ k * (32*d*weighted A N) := calc
    _ ≤ 16*d*k*M*(∑ i ∈ range k, f i) := summed
    _ = (16*d*k)*(M*(∑ i ∈ range k, f i)) := by ring
    _ ≤ (16*d*k)*(2*weighted A N) := Nat.mul_le_mul_left _ payments
    _ = _ := by ring
  have cut := Nat.le_of_mul_le_mul_left scaled hk
  calc
    2^(16*k+4) = 16 * 2^(16*k) := by norm_num [pow_add,Nat.mul_comm]
    _ ≤ 16*(32*d*weighted A N) := Nat.mul_le_mul_left 16 cut
    _ = _ := by ring

/-- A single lower bound works at every sufficiently large integer horizon. -/
theorem weighted_eventual_lower (A : Set ℕ) {d J : ℕ}
    (dense : ∀ j ≥ J, 2^j ≤ d*j*(marks A (2^j)).card^2) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, N ≤ 33554432*d*weighted A N := by
  let K := max 1 (max d J)
  refine ⟨2^(16*K+4), ?_⟩
  intro N hN
  let t := Nat.log 2 N
  let k := (t-4)/16
  have ht : 16*K+4 ≤ t := Nat.le_log_of_pow_le (by decide) hN
  have hp : 0 < N := (by positivity : 0 < (2 : ℕ)^(16*K+4)).trans_le hN
  have tlo : 2^t ≤ N := Nat.pow_log_le_self 2 hp.ne'
  have thi : N < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) N
  have hk : K ≤ k := by dsimp [k]; omega
  have fit : 16*k+4 ≤ t := by dsimp [k]; omega
  have top : t+1 ≤ (16*k+4)+16 := by dsimp [k]; omega
  have k1 : 1 ≤ K := le_max_left _ _
  have kd : d ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have kJ : J ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have inc : 2^(16*k+4) ≤ N := (Nat.pow_le_pow_right (by decide) fit).trans tlo
  have base := weighted_dyadic_lower A dense (lt_of_lt_of_le (by omega : 0<K) hk)
    (kd.trans hk) (kJ.trans hk)
  calc
    N ≤ 2^((16*k+4)+16) := thi.le.trans (Nat.pow_le_pow_right (by decide) top)
    _ = 2^(16*k+4)*65536 := by norm_num [pow_add]
    _ ≤ (512*d*weighted A (2^(16*k+4)))*65536 := Nat.mul_le_mul_right _ base
    _ ≤ (512*d*weighted A N)*65536 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (weighted_mono A inc))
    _ = _ := by ring

/-- One prescribed lower mark already supplies a weight for every later mark
through the chosen horizon. -/
theorem weighted_fixed_mark_lower {A : Set ℕ} {a N : ℕ} (ha : a ∈ A) (h : a ≤ N) :
    ((marks A N).card-(marks A a).card)*weight N a ≤ weighted A N := by
  have lo : weight N a ≤ ∑ x ∈ marks A a, weight N x :=
    single_le_sum (fun x _ => Nat.zero_le (weight N x)) (mem_marks.mpr ⟨ha,le_rfl⟩)
  exact (Nat.mul_le_mul_left _ lo).trans (weighted_sandwich h).1

/-- At powers of four, a polynomial lower bound on normalized mark counts
yields a polynomial lower bound on the same endpoint statistic. This finite
inequality uses an arbitrary fixed mark and makes its initial cost explicit. -/
theorem weighted_four_polynomial {A : Set ℕ} {a r k h : ℕ} (ha : a ∈ A)
    (hra : a+1 ≤ 4^r) (hrk : r ≤ k)
    (tail : 2*(marks A a).card ≤ (marks A (4^k)).card)
    (dense : 2^k ≤ k^h*(marks A (4^k)).card) :
    4^k ≤ 2^(r+1)*k^h*weighted A (4^k) := by
  have inc : (4:ℕ)^r ≤ 4^k := Nat.pow_le_pow_right (by decide) hrk
  have squared (u : ℕ) : ((2 : ℕ)^u)^2 = 4^u := calc
    _ = 2^(u*2) := (pow_mul 2 u 2).symm
    _ = 2^(2*u) := by rw [Nat.mul_comm u 2]
    _ = _ := pow_mul (2 : ℕ) 2 u
  have pay : 2^(k-r) ≤ weight (4^k) a := by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le (by omega : 0 < a+1)).mpr
    calc
      (2^(k-r))^2*(a+1) ≤ (2^(k-r))^2*4^r := Nat.mul_le_mul_left _ hra
      _ = (4:ℕ)^(k-r)*4^r := by rw [squared]
      _ = 4^k := by rw [← pow_add,Nat.sub_add_cancel hrk]
  let M := (marks A (4^k)).card
  let T := M-(marks A a).card
  have mid : M ≤ 2*T := by dsimp [T,M]; omega
  have product : T*2^(k-r) ≤ weighted A (4^k) :=
    (Nat.mul_le_mul_left T pay).trans (weighted_fixed_mark_lower ha (by omega))
  have ratio : M*2^(k-r) ≤ 2*weighted A (4^k) := calc
    _ ≤ (2*T)*2^(k-r) := Nat.mul_le_mul_right _ mid
    _ = 2*(T*2^(k-r)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 product
  calc
    4^k = (2:ℕ)^k * (2^(k-r)*2^r) := by
      rw [← pow_add (2 : ℕ) (k-r) r,Nat.sub_add_cancel hrk,← pow_add]
      change ((2:ℕ)^2)^k = 2^(k+k)
      rw [← pow_mul,show 2*k=k+k by omega]
    _ ≤ (k^h*M)*(2^(k-r)*2^r) := Nat.mul_le_mul_right _ dense
    _ = (2^r*k^h)*(M*2^(k-r)) := by ring
    _ ≤ (2^r*k^h)*(2*weighted A (4^k)) := Nat.mul_le_mul_left _ ratio
    _ = _ := by rw [pow_succ]; ring

end W96PeakEndpointCounts
