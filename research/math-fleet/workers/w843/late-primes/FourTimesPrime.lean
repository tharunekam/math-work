import LocalGap

/-! Adding one odd prime when every preceding gap is smaller than four times that prime. -/

namespace Fleet687.Progression

theorem next_survivor_toward {a : ℕ → ℕ} {z y u v : ℕ}
    (vold : survivesThrough a z y v) (uv : u < v) :
    ∃ k, survivesThrough a z y k ∧ u < k ∧ k ≤ v ∧ k-u ≤ Erdos687.Y z + 1 := by
  let G := Erdos687.Y z + 1
  by_cases near : v-u ≤ G
  · exact ⟨v, vold, uv, le_rfl, near⟩
  obtain ⟨k, hk, upper, free⟩ := next_survivor a z u
  have bounds := Finset.mem_Icc.mp vold.1
  change k ≤ u+G at upper
  exact ⟨k, ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, free⟩,
    hk, by omega, by change k-u ≤ G; omega⟩

private theorem only_double_step {p u v : ℕ} (hp : 0 < p) (uv : u < v)
    (small : v-u < 4*p) (multiple : 2*p ∣ v-u) : v = u+2*p := by
  obtain ⟨m, eq⟩ := multiple
  by_cases zero : m = 0
  · simp [zero] at eq
    omega
  by_cases one : m = 1
  · simp [one] at eq
    omega
  have twice := Nat.mul_le_mul_left (2*p) (show 2 ≤ m by omega)
  omega

private theorem triple_misses_three {a : ℕ → ℕ} {z y u p : ℕ} (three : 3 ≤ z)
    (coprime : p % 3 ≠ 0) (h0 : survivesThrough a z y u)
    (h1 : survivesThrough a z y (u+2*p)) (h2 : survivesThrough a z y (u+4*p)) : False := by
  have b0 : u % 3 ≠ a 3 % 3 := fun eq => h0.2 ⟨3, three, Nat.prime_three, eq⟩
  have b1 : (u+2*p) % 3 ≠ a 3 % 3 := fun eq => h1.2 ⟨3, three, Nat.prime_three, eq⟩
  have b2 : (u+4*p) % 3 ≠ a 3 % 3 := fun eq => h2.2 ⟨3, three, Nat.prime_three, eq⟩
  have table : ∀ t : Fin 3, ∀ s : Fin 3, s.val ≠ 0 → ∀ r : Fin 3,
      t.val = r.val ∨ (t.val + 2*s.val)%3 = r.val ∨ (t.val + 4*s.val)%3 = r.val := by decide
  have reduced (c : ℕ) : (u+c*p)%3 = (u%3+c*(p%3))%3 := by
    calc
      _ = (u%3 + (c*p)%3)%3 := Nat.add_mod ..
      _ = (u%3 + (c*(p%3))%3)%3 := by rw [Nat.mul_mod_mod]
      _ = _ := by simp only [Nat.add_mod_mod]
  let t : Fin 3 := ⟨u%3, Nat.mod_lt _ (by decide)⟩
  let s : Fin 3 := ⟨p%3, Nat.mod_lt _ (by decide)⟩
  let r : Fin 3 := ⟨a 3%3, Nat.mod_lt _ (by decide)⟩
  rcases table t s coprime r with hit | hit | hit
  · exact b0 hit
  · exact b1 ((reduced 2).trans hit)
  · exact b2 ((reduced 4).trans hit)

/-- Earlier survivors in a covered interval agree modulo both 2 and the last prime. -/
theorem survivor_difference_dvd {x z p y : ℕ} (two : 2 ≤ z) (zp : z < p)
    (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q = p) (a : ℕ → ℕ)
    (cover : ∀ n ∈ Finset.Icc 1 y, ∃ q ≤ x, q.Prime ∧ n ≡ a q [MOD q])
    {u v : ℕ} (hu : survivesThrough a z y u) (hv : survivesThrough a z y v)
    (uv : u < v) : 2*p ∣ v-u := by
  have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two prime).mpr (by omega)
  have in_row {u} (hu : survivesThrough a z y u) : u ≡ a p [MOD p] := by
    obtain ⟨q, qx, hq, eq⟩ := cover u hu.1
    have zq : z < q := by
      by_contra! qz
      exact hu.2 ⟨q, qz, hq, eq⟩
    obtain rfl := only q qx hq zq
    exact eq
  have no_u : u%2 ≠ a 2%2 := fun e => hu.2 ⟨2, by omega, Nat.prime_two, e⟩
  have no_v : v%2 ≠ a 2%2 := fun e => hv.2 ⟨2, by omega, Nat.prime_two, e⟩
  have same : u ≡ v [MOD 2] := by change u%2 = v%2; omega
  exact (Nat.modEq_iff_dvd' uv.le).mp
    ((Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨same, (in_row hu).trans (in_row hv).symm⟩)

/-- In any fully covered interval, two distinct earlier survivors are exactly
2p apart whenever the old maximum gap is strictly below 4p. Consequently a
single new class can erase at most two old survivors in such an interval. -/
theorem survivor_pair_at_four_times {x z p y : ℕ} (three : 3 ≤ z)
    (zp : z < p) (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q = p)
    (gap : Erdos687.Y z + 1 < 4*p) (a : ℕ → ℕ)
    (cover : ∀ n ∈ Finset.Icc 1 y, ∃ q ≤ x, q.Prime ∧ n ≡ a q [MOD q]) :
    ∀ u v : ℕ, survivesThrough a z y u → survivesThrough a z y v → u < v → v = u+2*p := by
  have rem : p % 3 ≠ 0 := by
    intro h
    have dv : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime prime).mp dv with h | h <;> omega
  intro u v hu hv uv
  obtain ⟨k, hk, uk, kv, short⟩ := next_survivor_toward hv uv
  have kpos := only_double_step prime.pos uk (lt_of_le_of_lt short gap) (survivor_difference_dvd (by omega) zp prime only a cover hu hk uk)
  by_contra ne
  have before : k < v := by omega
  obtain ⟨l, hl, kl, _, short2⟩ := next_survivor_toward hv before
  have lpos := only_double_step prime.pos kl (lt_of_le_of_lt short2 gap) (survivor_difference_dvd (by omega) zp prime only a cover hk hl kl)
  have left : survivesThrough a z y (u+2*p) := kpos ▸ hk
  have right : survivesThrough a z y (u+4*p) := by
    have eq : l = u+4*p := by omega
    exact eq ▸ hl
  exact triple_misses_three three rem hu left right

/-- The first and last intervals of length Y(z)+1 each contain an earlier
survivor. They cannot be more than 2p apart in a fully covered interval. -/
theorem next_prime_bound_four_times {x z p : ℕ} (three : 3 ≤ z)
    (zp : z < p) (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q = p)
    (gap : Erdos687.Y z + 1 < 4*p) :
    Erdos687.Y x < 2*(Erdos687.Y z + 1) + 2*p := by
  let G := Erdos687.Y z + 1
  apply Y_lt_of_noncover
  rintro ⟨a, full⟩
  obtain ⟨u, up, ub, mu⟩ := next_survivor a z 0
  obtain ⟨v, vp, vb, mv⟩ := next_survivor a z (G+2*p)
  change u ≤ 0+G at ub
  change v ≤ G+2*p+G at vb
  have hu : survivesThrough a z (2*G+2*p) u :=
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, mu⟩
  have hv : survivesThrough a z (2*G+2*p) v :=
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, mv⟩
  have forced := survivor_pair_at_four_times three zp prime only gap a full u v hu hv (by omega)
  omega

#print axioms next_survivor_toward
#print axioms survivor_difference_dvd
#print axioms survivor_pair_at_four_times
#print axioms next_prime_bound_four_times

end Fleet687.Progression
