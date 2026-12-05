import MersenneSupplierWindow

/-! The least terminal of a finite supplier component is determined by its
reciprocal-product gap whenever every terminal has odd Mersenne exponent. -/
namespace MersenneSupplierRigidity

open scoped BigOperators

private def reciprocal (p : ℕ) : ℚ := 1 / ((p : ℚ) - 1)

private theorem decay {p t : ℕ} (ht : 1 < t) (edge : 2*t ≤ p+1) :
    reciprocal p + reciprocal p ≤ reciprocal t := by
  have h : (2 : ℚ)*t ≤ p+1 := by exact_mod_cast edge
  have ht' : (1 : ℚ) < t := by exact_mod_cast ht
  have hpos : 0 < (p : ℚ)-1 := by linarith
  unfold reciprocal
  calc
    _ = 2 / ((p : ℚ) - 1) := by ring
    _ ≤ 1 / ((t : ℚ) - 1) :=
      (div_le_div_iff₀ hpos (sub_pos.mpr ht')).mpr (by linarith)

private theorem exponent_index {r t u v : ℕ} (hr : r+1=2^u) (ht : t+1=2^v)
    (smallest : r ≤ t) (ou : Odd u) (ov : Odd v) :
    ∃ i : ℕ, t+1=(r+1)*4^i := by
  have uv : u ≤ v := by
    by_contra! h
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show v+1 ≤ u by omega)
    rw [pow_succ, ← ht, ← hr] at p
    omega
  obtain ⟨a, ha⟩ := ou
  obtain ⟨b, hb⟩ := ov
  have es : v = u+2*(b-a) := by omega
  refine ⟨b-a, ?_⟩
  norm_num [ht, hr, es, pow_add, pow_mul]

private theorem reciprocal_bound {r t i : ℕ} (hr : 1 < r) (ht : 1 < t)
    (form : t+1=(r+1)*4^i) :
    reciprocal t ≤ reciprocal r * (1/4 : ℚ)^i := by
  have hr' : (1 : ℚ) < r := by exact_mod_cast hr
  have ht' : (1 : ℚ) < t := by exact_mod_cast ht
  have eqn : (t : ℚ)+1=(r+1)*4^i := by exact_mod_cast form
  have power : (1 : ℚ) ≤ 4^i := one_le_pow₀ (by norm_num)
  have pd : 0 < ((r : ℚ)-1)*4^i := mul_pos (sub_pos.mpr hr') (pow_pos (by norm_num) i)
  unfold reciprocal
  calc
    1 / ((t : ℚ)-1) ≤ 1 / (((r : ℚ)-1)*4^i) :=
      (div_le_div_iff₀ (sub_pos.mpr ht') pd).mpr (by nlinarith)
    _ = _ := by rw [div_pow, one_pow]; ring

/-- A strict lower bound on the actual product gap and the disjoint-child
inequality determine the least terminal's exponent, independently of the
number of terminals or the prime factors in the binary half-exponent. -/
theorem least_terminal (P T : Finset ℕ) (sub : T ⊆ P) (next : ℕ → ℕ)
    (r s : ℕ) (hr : r ∈ T) (smallest : ∀ t ∈ T, r ≤ t)
    (four : 4 ≤ 2^(2*s)) (large : ∀ p ∈ P, 2^(2*s) < p)
    (inside : ∀ p ∈ P \ T, next p ∈ P)
    (unique : Set.InjOn next (↑(P \ T) : Set ℕ))
    (edge : ∀ p ∈ P \ T, 2*next p ≤ p+1)
    (mersenne : ∀ t ∈ T, ∃ v : ℕ, Odd v ∧ t+1=2^v)
    (gap : (63 : ℚ)/(64*((2 : ℚ)^(2*s)+1)) <
      1 - ∏ p ∈ P, (1 - 1/((p : ℚ)+1))) :
    r+1=2^(2*s+1) := by
  classical
  have pos (p : ℕ) (hp : p ∈ P) : 1 < p := by
    have := large p hp
    omega
  obtain ⟨u, hu, ru⟩ := mersenne r hr
  have indices (t : ℕ) (ht : t ∈ T) : ∃ i : ℕ, t+1=(r+1)*4^i := by
    obtain ⟨v, hv, tv⟩ := mersenne t ht
    exact exponent_index ru tv (smallest t ht) hu hv
  let idx (t : ℕ) := if h : t ∈ T then Classical.choose (indices t h) else 0
  have form (t : ℕ) (ht : t ∈ T) : t+1=(r+1)*4^(idx t) := by
    simpa only [idx, dif_pos ht] using Classical.choose_spec (indices t ht)
  have inj : Set.InjOn idx (↑T : Set ℕ) := by
    intro a ha b hb he
    have ea := form a ha
    have eb := form b hb
    rw [he, ← eb] at ea
    omega
  let N := 1+∑ t ∈ T, idx t
  have bound (t : ℕ) (ht : t ∈ T) : idx t < N := by
    have h : idx t ≤ ∑ j ∈ T, idx j := Finset.single_le_sum (fun j _ => Nat.zero_le (idx j)) ht
    dsimp [N]
    omega
  have positive (p : ℕ) (hp : p ∈ P) : 0 < (p : ℚ)-1 := by
    have h : (1 : ℚ) < p := by exact_mod_cast pos p hp
    linarith
  have vpos (p : ℕ) (hp : p ∈ P) : 0 ≤ reciprocal p :=
    div_nonneg zero_le_one (positive p hp).le
  have geom := MersenneSupplierWindow.geometric_bound T idx reciprocal (reciprocal r) N
    (vpos r (sub hr)) inj bound (fun t ht =>
      reciprocal_bound (pos r (sub hr)) (pos t (sub ht)) (form t ht))
  have paths := MersenneSupplierWindow.terminal_sum P T sub next reciprocal vpos inside unique
    (fun p hp => decay (pos (next p) (inside p hp)) (edge p hp))
  have prod := MersenneSupplierWindow.complement_product P (fun p => 1/((p : ℚ)+1)) (by
    intro p hp
    have h := positive p hp
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩)
  have bigger : (∑ p ∈ P, 1 / ((p : ℚ)+1)) ≤ ∑ p ∈ P, reciprocal p := by
    apply Finset.sum_le_sum
    intro p hp
    exact (div_le_div_iff₀ (by positivity) (positive p hp)).mpr (by linarith)
  have total : (63 : ℚ)/(64*((2 : ℚ)^(2*s)+1)) < (8/3)/((r : ℚ)-1) := by
    calc
      _ < _ := gap
      _ ≤ _ := prod
      _ ≤ _ := bigger
      _ ≤ _ := paths
      _ ≤ 2*(reciprocal r*(4/3)) := mul_le_mul_of_nonneg_left geom (by norm_num)
      _ = _ := by unfold reciprocal; ring
  have cross := (div_lt_div_iff₀ (by positivity) (positive r (sub hr))).mp total
  have estimate : (189 : ℚ)*((r : ℚ)+1) < 512*(2 : ℚ)^(2*s)+890 := by linarith
  have estNat : 189*(r+1) < 512*2^(2*s)+890 := by exact_mod_cast estimate
  have lo : 2^(2*s) < r+1 := (large r (sub hr)).trans (Nat.lt_succ_self r)
  rw [ru] at estNat lo
  exact ru.trans (congrArg (fun k : ℕ => 2^k)
    (MersenneSupplierWindow.exact_exponent four lo estNat))

/-- The uncharged cyclotomic product gives both hypotheses on the reciprocal
gap and the sizes of the primes in the least-terminal theorem. -/
theorem uncharged_product (P : Finset ℕ) (X Y : ℕ) (hX : 0 < X)
    (hY : 64*X < Y) (hp : ∀ p ∈ P, 0 < p)
    (balance : (∏ p ∈ P, (1 + 1 / (p : ℚ))) =
      ((X : ℚ)+1)*Y/(X*((Y : ℚ)+1))) :
    (∀ p ∈ P, X < p) ∧ (63 : ℚ)/(64*((X : ℚ)+1)) <
      1 - ∏ p ∈ P, (1-1/((p : ℚ)+1)) := by
  classical
  have xpos : (0 : ℚ) < X := by exact_mod_cast hX
  have h64 : (64 : ℚ)*X < Y := by exact_mod_cast hY
  have ypos : (0 : ℚ) < Y := by linarith
  have y1 : (0 : ℚ) < (Y : ℚ)+1 := by linarith
  have x1 : (0 : ℚ) < (X : ℚ)+1 := by linarith
  constructor
  · intro p h
    have sub : ({p} : Finset ℕ) ⊆ P := Finset.singleton_subset_iff.mpr h
    have prods : (∏ a ∈ ({p} : Finset ℕ), (1 + 1 / (a : ℚ))) ≤
        ∏ a ∈ P, (1 + 1 / (a : ℚ)) :=
      Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity)
        (fun a _ _ => le_add_of_nonneg_right (by positivity))
    simp only [Finset.prod_singleton, balance] at prods
    have bound : ((X : ℚ)+1)*Y/(X*((Y : ℚ)+1)) < ((X : ℚ)+1)/X := by
      apply (div_lt_div_iff₀ (mul_pos xpos y1) xpos).mpr
      nlinarith [mul_pos x1 xpos]
    have pos : (0 : ℚ) < p := by exact_mod_cast hp p h
    have comp := (lt_div_iff₀ xpos).mp (prods.trans_lt bound)
    have small : (1 / (p : ℚ))*X < 1 := by linarith [show
        (1+1/(p : ℚ))*(X : ℚ) = X+(1/(p : ℚ))*X by ring]
    rw [one_div, mul_comm, ← div_eq_mul_inv] at small
    exact_mod_cast (show (X : ℚ) < p by simpa using (div_lt_iff₀ pos).mp small)
  · have pair : (∏ p ∈ P, (1 - 1/((p : ℚ)+1))) *
        (∏ p ∈ P, (1 + 1/(p : ℚ))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro p h
      have pos : (0 : ℚ) < p := by exact_mod_cast hp p h
      have den : (p : ℚ)+1 ≠ 0 := by linarith
      field_simp [pos.ne', den] <;> ring
    rw [balance] at pair
    have denom : (X : ℚ)*((Y : ℚ)+1) ≠ 0 := (mul_pos xpos y1).ne'
    rw [← mul_div_assoc, div_eq_iff denom] at pair
    let Z := ∏ p ∈ P, (1 - 1/((p : ℚ)+1))
    change Z * (((X : ℚ)+1)*Y) = 1*(X*((Y : ℚ)+1)) at pair
    change (63 : ℚ)/(64*((X : ℚ)+1)) < 1-Z
    apply (div_lt_iff₀ (mul_pos (by norm_num) x1)).mpr
    apply (mul_lt_mul_right ypos).mp
    nlinarith only [pair, h64]

/-- Specialize the reciprocal gap to the lightest terminal of a component
whose numerator and denominator satisfy the exact cyclotomic balance. -/
theorem least_terminal_of_balance (P T : Finset ℕ) (sub : T ⊆ P) (next : ℕ → ℕ)
    (r s Y : ℕ) (hr : r ∈ T) (smallest : ∀ t ∈ T, r ≤ t)
    (four : 4 ≤ 2^(2*s)) (far : 64*2^(2*s) < Y) (hp : ∀ p ∈ P, 0 < p)
    (inside : ∀ p ∈ P \ T, next p ∈ P)
    (unique : Set.InjOn next (↑(P \ T) : Set ℕ))
    (edge : ∀ p ∈ P \ T, 2*next p ≤ p+1)
    (mersenne : ∀ t ∈ T, ∃ v : ℕ, Odd v ∧ t+1=2^v)
    (balance : (∏ p ∈ P, (1 + 1/(p : ℚ))) =
      ((2 : ℚ)^(2*s)+1)*Y/(2^(2*s)*((Y : ℚ)+1))) :
    r+1=2^(2*s+1) := by
  have facts := uncharged_product P (2^(2*s)) Y (by positivity) far hp (by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using balance)
  exact least_terminal P T sub next r s hr smallest four facts.1 inside unique edge mersenne
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using facts.2)

end MersenneSupplierRigidity
