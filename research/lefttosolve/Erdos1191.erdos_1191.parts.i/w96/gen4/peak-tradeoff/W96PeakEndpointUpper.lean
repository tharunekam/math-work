import W96PeakEndpointCounts
import W96PeakQuad

/-! # Square-root weighted lower marks

The square-root weights on marks in squared-endpoint intervals occur in the
canonical R3.H1 proof and in Connor Anderson's R3.H2.R1 block estimate.
We use W96PeakQuad.capacity for the population increments and sum the
intervals to obtain a bound for the entire integer-weighted prefix.
-/

namespace W96PeakEndpointUpper

open Finset W96PeakQuad W96PeakHardy W96PeakEndpointCounts

private theorem two_sq (i : ℕ) : ((2:ℕ)^i)^2=4^i := by
  rw [← pow_mul, Nat.mul_comm, pow_mul] <;> rfl

def shell (S : Finset ℕ) (i : ℕ) := count S (4^(i+1))-count S (4^i)

def band (S : Finset ℕ) (a k : ℕ) :=
  ∑ i ∈ range k, 2^(k-(i+1))*shell S (a+i)

theorem band_add (S : Finset ℕ) (a n k : ℕ) :
    band S a (n+k)=2^k*band S a n+band S (a+n) k := by
  unfold band
  rw [sum_range_add,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    rw [show n+k-(i+1)=k+(n-(i+1)) by omega,pow_add]
    ring
  · apply sum_congr rfl
    intro i _
    rw [show n+k-(n+i+1)=k-(i+1) by omega,add_assoc]

/-- The upper half in the logarithm of the physical cutoff has bounded
squared shell mass. This is the only Sidon input to the doubling argument. -/
theorem band_square {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0∉S) (n : ℕ) :
    (band S n n)^2 ≤ 6*n*(4^n)^2 := by
  let H : ℕ := 4^n
  have hH : 0<H := by dsimp [H]; positivity
  have p := count_sq sid pos (Nat.mul_pos hH hH)
  have bound : count S (H*H) ≤ 2*H := by
    by_contra! high
    have hl := Nat.pow_le_pow_left (show 2*H+1 ≤ count S (H*H) by omega) 2
    nlinarith only [p,hl,Nat.zero_le H]
  have cap := capacity sid pos hH hH n
  change H^2*(H*(count S H)^2+mass (increment S H) n) ≤
    H*(H+H)*(H*count S (H*H)+H^2) at cap
  have hs : mass (increment S H) n ≤ 6*H^2 := by
    refine Nat.le_of_mul_le_mul_left (a:=H^2) ?_ (by positivity)
    have up := Nat.mul_le_mul_left (2*H^3) bound
    nlinarith only [cap,up,Nat.zero_le (H^3*(count S H)^2)]
  have diff (i : ℕ) : shell S (n+i)=increment S H (i+1) := by
    simp only [shell,increment,H,Nat.add_one_sub_one]
    rw [show n+i+1=n+(i+1) by omega,pow_add,pow_add]
  let f (i : ℕ) := 2^(n-(i+1))*shell S (n+i)
  have cs := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℕ)) f
  have eq : (∑ i ∈ range n, f i^2)=mass (increment S H) n := by
    rw [mass_eq_sum]
    exact sum_congr rfl (fun i _ => by simp only [f,mul_pow,two_sq,diff])
  have c : (band S n n)^2 ≤ n*mass (increment S H) n := by
    simpa only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,eq] using cs
  exact c.trans (by nlinarith only [Nat.mul_le_mul_left n hs])

private theorem split_square (a b : ℕ) : 3*(a+b)^2≤4*a^2+12*b^2 := by
  zify
  nlinarith only [sq_nonneg ((a:ℤ)-3*b)]

private theorem powers_band {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (pos : 0∉S) (e : ℕ) :
    let n:=2^e; (band S 0 n)^2 ≤ 64*n*4^n := by
  induction e with
  | zero =>
    have bound := count_sq sid pos (by decide : 0<4)
    have low : shell S 0≤count S 4 := by simp [shell]
    have sq := Nat.pow_le_pow_left low 2
    simp only [pow_zero,pow_one]
    simp only [band,sum_range_one,Nat.sub_self,pow_zero,one_mul,zero_add]
    omega
  | succ e ih =>
    let n : ℕ := 2^e
    change (band S 0 n)^2≤64*n*4^n at ih
    change (band S 0 (2^(e+1)))^2≤64*(2^(e+1))*4^(2^(e+1))
    rw [show 2^(e+1)=n+n by simp [n,pow_succ]; omega,
      band_add,zero_add,pow_add]
    have split := split_square (2^n*band S 0 n) (band S n n)
    rw [mul_pow,two_sq] at split
    have early := Nat.mul_le_mul_left (4^n) ih
    have late := band_square sid pos n
    nlinarith only [split,early,late]

/-- Every initial interval of shell indices has square-root growth after
division by 2^n. No power-of-two restriction is placed on n. -/
theorem prefix_band_square {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (pos : 0∉S) (n : ℕ) :
    (band S 0 n)^2≤128*n*4^n := by
  by_cases hz : n=0
  · simp [hz,band]
  let e := Nat.log 2 n
  have first : 2^e≤n := Nat.pow_log_le_self 2 hz
  have last : n≤2^(e+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le last
  have upper : n+k≤2*n := by
    rw [←hk,pow_succ]; omega
  have big := powers_band sid pos (e+1)
  change (band S 0 (2^(e+1)))^2≤64*(2^(e+1))*4^(2^(e+1)) at big
  rw [hk,pow_add] at big
  have incl : 2^k*band S 0 n ≤ band S 0 (n+k) := by rw [band_add]; omega
  have scaled := Nat.pow_le_pow_left incl 2
  rw [mul_pow,two_sq] at scaled
  refine Nat.le_of_mul_le_mul_left (a:=4^k) ?_ (by positivity)
  have rhs := Nat.mul_le_mul_right (64*4^n*4^k) upper
  nlinarith only [big,scaled,rhs]


private theorem shell_weight {j k a : ℕ} (hj : j≤k) (ha : 4^j≤a+1) :
    weight (4^k) a ≤ 2^(k-j) := by
  have eq : (4:ℕ)^k=4^j*4^(k-j) := by rw [←pow_add,show j+(k-j)=k by omega]
  have q : 4^k/(a+1)≤4^(k-j) := Nat.div_le_of_le_mul
    (eq.le.trans (Nat.mul_le_mul_right _ ha))
  unfold weight
  rw [←two_sq (k-j)] at q
  exact (Nat.sqrt_le_sqrt q).trans (Nat.sqrt_eq' _).le

private theorem weight_sum_bound (S : Finset ℕ) (k : ℕ) :
    ∀ j≤k, (∑ x ∈ S.filter (·≤4^j), weight (4^k) x) ≤
      2^k*count S 1+2*2^(k-j)*band S 0 j := by
  intro j
  induction j with
  | zero =>
    intro _
    have h := sum_le_sum (s:=S.filter (·≤1)) (fun x _ =>
      shell_weight (k:=k) (j:=0) (a:=x) (by omega) (by simp))
    simpa only [Nat.sub_zero,pow_zero,band,sum_range_zero,mul_zero,add_zero,
      sum_const,nsmul_eq_mul,count,mul_comm] using h
  | succ j ih =>
    intro hj
    let U := S.filter (·≤4^j)
    let V := S.filter (·≤4^(j+1))
    have uv : U⊆V := by
      intro x hx
      obtain ⟨hs,le⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hs,le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    have high (x : ℕ) (hx : x∈V \ U) : 4^j≤x+1 := by
      obtain ⟨hv,hu⟩ := mem_sdiff.mp hx
      have hS := (mem_filter.mp hv).1
      have ne : ¬x≤4^j := fun h => hu (mem_filter.mpr ⟨hS,h⟩)
      omega
    have hsum := sum_le_sum (s:=V \ U) (fun x hx =>
      shell_weight (k:=k) (show j≤k by omega) (high x hx))
    have card : (V \ U).card=shell S j := card_sdiff_of_subset uv
    have tail : (∑ x ∈ V \ U, weight (4^k) x) ≤ 2^(k-j)*shell S j := by
      simpa only [sum_const,nsmul_eq_mul,card,mul_comm] using hsum
    have prev := ih (by omega)
    have joined := add_le_add tail prev
    change _+(∑ x ∈ U, weight (4^k) x)≤_ at joined
    rw [sum_sdiff uv] at joined
    have rec : band S 0 (j+1)=2*band S 0 j+shell S j := by
      rw [band_add]
      simp [band]
    have pw : (2:ℕ)^(k-j)=2*2^(k-(j+1)) := by
      rw [←pow_succ',show k-(j+1)+1=k-j by omega]
    rw [rec]
    rw [pw] at joined
    nlinarith only [joined]

/-- All lower marks, including a possible zero, have total natural square-root
weight O(sqrt(n·4^n)). The statement is uniform over all finite Sidon sets. -/
theorem mark_weight_square {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (n : ℕ) :
    (∑ x ∈ S.filter (·≤4^n), weight (4^n) x)^2 ≤ 1042*(n+1)*4^n := by
  classical
  let U := S.erase 0
  have us : IsSidon (U:Set ℕ) := by
    intro a ha b hb c hc d hd eq
    exact sid a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2 d (mem_erase.mp hd).2 eq
  have pos : 0∉U := by simp [U]
  have base := count_sq us pos (by decide : 0<1)
  have c1 : count U 1≤2 := by nlinarith only [base]
  have early := weight_sum_bound U n n le_rfl
  simp only [Nat.sub_self,pow_zero,mul_one] at early
  have rangeSum : (∑ x ∈ S.filter (·≤4^n), weight (4^n) x) ≤
      (∑ x ∈ U.filter (·≤4^n), weight (4^n) x)+2^n := by
    have sub : S.filter (·≤4^n) ⊆ insert 0 (U.filter (·≤4^n)) := by
      intro x hx
      by_cases z : x=0
      · simp [z]
      · obtain ⟨hs,low⟩ := mem_filter.mp hx
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨z,hs⟩,low⟩)
    have zero : 0∉U.filter (·≤4^n) := by simp [U]
    have bound := sum_le_sum_of_subset_of_nonneg sub
      (f:=weight (4^n)) (by intros; positivity)
    rw [sum_insert zero] at bound
    have w0 := shell_weight (j:=0) (k:=n) (a:=0) (by omega) (by simp)
    simp only [Nat.sub_zero] at w0
    omega
  have b : (∑ x ∈ S.filter (·≤4^n), weight (4^n) x) ≤
      3*2^n+2*band U 0 n := by
    nlinarith only [rangeSum,early,Nat.mul_le_mul_left (2^n) c1]
  have square (a b : ℕ) : (a+b)^2≤2*a^2+2*b^2 := by
    zify
    nlinarith only [sq_nonneg ((a:ℤ)-b)]
  have sq := (Nat.pow_le_pow_left b 2).trans (square _ _)
  rw [mul_pow,mul_pow,two_sq] at sq
  have energy := prefix_band_square us pos n
  nlinarith only [sq,energy,Nat.zero_le ((4:ℕ)^n)]

/-- A dyadic outer population controls the single endpoint statistic at
that horizon. This includes imperfect rulers and rulers containing zero. -/
theorem weighted_square {A : Set ℕ} (sid : IsSidon A) (n : ℕ) :
    (weighted A (4^n))^2≤1042*(n+1)*4^n*((marks A (4^n+4^n)).card)^2 := by
  let S := marks A (4^n)
  have sub : (S:Set ℕ)⊆A := fun _ hx => (mem_marks.mp hx).1
  have e : S.filter (·≤4^n)=S := by
    ext x
    simp only [mem_filter,and_iff_left_iff_imp]
    exact fun h => (mem_marks.mp h).2
  have hs : IsSidon (S:Set ℕ) := fun a ha b hb c hc d hd =>
    sid a (sub ha) b (sub hb) c (sub hc) d (sub hd)
  have cost := mark_weight_square hs n
  rw [e] at cost
  have upper := (weighted_sandwich (A:=A) (X:=4^n) (N:=4^n) le_rfl).2
  have sq := Nat.pow_le_pow_left upper 2
  rw [mul_pow] at sq
  exact sq.trans (by simpa [S,mul_comm] using
    Nat.mul_le_mul_left ((marks A (4^n+4^n)).card^2) cost)

end W96PeakEndpointUpper
