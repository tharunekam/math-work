module
public import AnnularLabels

@[expose] public section
namespace Erdos1191.FiniteDensity
open Finset EndpointTriangle EndpointScale

theorem population_square (b : ℕ → ℕ) (h : Consistent b) (r : ℕ) :
    (count b r)^2≤4*4^r := by
  have cap := interval_capacity b h (markPrefix b (4^r)) (4^r) (fun _ hx => (in_prefix.mp hx).2)
    (fun x _ y hy => (Nat.sub_le y x).trans (in_prefix.mp hy).1.2)
  have sub : markPrefix b (4^r) ⊆ Icc 1 (4^r) := fun x hx => mem_Icc.mpr (in_prefix.mp hx).1
  have trivial := card_le_card sub
  simp only [Nat.card_Icc] at trivial
  change (count b r)^2 ≤ count b r+2*4^r at cap
  change count b r≤ 4^r+1-1 at trivial
  omega

private theorem shells {old next Q X V : ℕ} (qpos : 0<Q) (cap : old^2≤4*V)
    (low : X≤Q*next^2) (sep : 16*Q*V≤X) :
    4*X ≤ 16*Q*(next-old)^2 := by
  have prev : (2*old)^2≤16*V := by nlinarith only [cap]
  have square : Q*(2*old)^2 ≤ Q*next^2 :=
    (Nat.mul_le_mul_left Q prev).trans (by nlinarith only [sep,low])
  have far : 2*old≤next := by
    by_contra! bad
    exact (Nat.not_lt_of_ge square) (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left bad (by decide : 2≠0)) qpos)
  have surplus : next≤2*(next-old) := by omega
  have more := Nat.mul_le_mul_left Q (Nat.pow_le_pow_left surplus 2)
  nlinarith only [low,more]

/-- A finite certificate for the occurrence of many gap labels with remote
lower endpoints, obtained from lower bounds at consecutive authentic H2 means.
All terms and every parameter in the conclusion are natural numbers. -/
theorem from_means (b : ℕ → ℕ) (h : Consistent b) (r k a G m : ℕ)
    (pos : 0<G) (size : G≤4^r)
    (separate : 16672*m^2*(r+k)≤4^a)
    (means : ∀ i, a≤i → i<k → 4^(r+i)≤m*value b (4^(r+i))) :
    let D := (Icc 1 G).filter (fun d => 4^r<b d ∧ b d≤4^(r+k))
    G*(k-a) ≤ 16672*m^2*(r+k)*(8*(count b (r+k)-count b r)+16*D.card) := by
  classical
  intro D
  let Q := 1042*m^2*(r+k)
  let v (i : ℕ) := ((count b (r+i):ℚ)-count b r)/(2:ℚ)^(r+i)
  have mono (j : ℕ) : count b r ≤ count b (r+j) := by
    apply card_le_card
    intro x hx
    obtain ⟨⟨xp,small⟩,xm⟩ := in_prefix.mp hx
    exact in_prefix.mpr ⟨⟨xp,small.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩,xm⟩
  have one (i) (ai : a≤i) (ik : i<k) : (1:ℚ) ≤ 16*(Q:ℚ)*(v (i+1))^2 := by
    let N := (4:ℕ)^(r+i)
    let Y := count b (r+i+1)
    have lo := CodeEnergy.count_lower b h (r+i) m (means i ai ik)
    have qle : 1042*m^2*(r+i+1) ≤ Q := Nat.mul_le_mul_left _ (by omega)
    have low : N≤Q*Y^2 := lo.trans (Nat.mul_le_mul_right _ qle)
    have qpos : 0<Q := by
      by_contra! z
      have zero : Q=0 := by omega
      rw [zero,Nat.zero_mul] at low
      exact (Nat.not_lt_of_ge low) (Nat.pow_pos (by decide))
    have sep : 16*Q*4^r ≤ N := by
      dsimp [N]
      rw [pow_add,Nat.mul_comm ((4:ℕ)^r)]
      have ord : 16*Q≤4^a := by simpa [Q,←Nat.mul_assoc] using separate
      exact Nat.mul_le_mul_right _ (ord.trans (Nat.pow_le_pow_right (by decide) ai))
    have point := shells qpos (population_square b h r) low sep
    have raw : (4:ℚ)^(r+i+1) ≤ 16*(Q:ℚ)*((Y:ℚ)-(count b r:ℚ))^2 := by
      have cast : (4:ℚ)*(N:ℚ) ≤ 16*(Q:ℚ)*((Y-count b r:ℕ):ℚ)^2 := by exact_mod_cast point
      rw [Nat.cast_sub (show count b r≤Y from mono (i+1))] at cast
      rw [pow_succ, mul_comm ((4:ℚ)^(r+i))]
      simpa [N] using cast
    have denom : ((2:ℚ)^(r+i+1))^2=4^(r+i+1) := by rw [←pow_mul,Nat.mul_comm _ 2,pow_mul]; norm_num
    change 1 ≤ 16*(Q:ℚ)*(((Y:ℚ)-count b r)/(2:ℚ)^(r+i+1))^2
    rw [div_pow,denom,←mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [one_mul] using raw
  let I := (range k).filter (fun i => a≤i)
  have num : I.card=k-a := by
    have eq : I=Ico a k := by ext x; simp [I,and_comm]
    rw [eq,Nat.card_Ico]
  have sum_one : ((k-a:ℕ):ℚ) ≤ ∑ i∈I, (16*(Q:ℚ)*(v (i+1))^2) := by
    have work := sum_le_sum (s:=I) (f:=fun _ => (1:ℚ)) (fun i hi =>
      one i (mem_filter.mp hi).2 (mem_range.mp (mem_filter.mp hi).1))
    simpa [num] using work
  have sub : I⊆range k := filter_subset .. 
  have weights := sum_le_sum_of_subset_of_nonneg (f:=fun i => (v (i+1))^2) sub (by intros; positivity)
  have totals : (∑ i∈range k, (v (i+1))^2) = ∑ i∈range (k+1), (v i)^2 := by
    rw [sum_range_succ']
    simp [v]
  rw [totals] at weights
  rw [←mul_sum] at sum_one
  have coeff : 0 ≤ 16*(Q:ℚ) := by positivity
  have work := sum_one.trans (mul_le_mul_of_nonneg_left weights coeff)
  have win := AnnularLabels.window b h r k G pos size
  change (G:ℚ)*(∑ i∈range (k+1), (v i)^2) ≤ 8*((count b (r+k):ℚ)-count b r)+16*D.card at win
  have pay := mul_le_mul_of_nonneg_left win coeff
  have left := mul_le_mul_of_nonneg_left work (show 0≤(G:ℚ) by positivity)
  have rat : (G:ℚ)*(k-a:ℕ) ≤ 16*(Q:ℚ)*(8*((count b (r+k):ℚ)-count b r)+16*D.card) := by
    linarith only [pay,left]
  rw [←Nat.cast_sub (R:=ℚ) (mono k)] at rat
  have nat : G*(k-a)≤16*Q*(8*(count b (r+k)-count b r)+16*D.card) := by exact_mod_cast rat
  simpa [Q,←Nat.mul_assoc] using nat

end Erdos1191.FiniteDensity
#print axioms Erdos1191.FiniteDensity.from_means
#print axioms Erdos1191.FiniteDensity.population_square
