import FourTimesPrime

/-! Finite gaps between forbidden rows bound the length of every one-prime extension. -/

namespace Fleet687.Progression

set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

/-- A block of forbidden row indices prevents two old surviving sites from lying far
apart. The construction only uses an old survivor in each interval of length Y(z)+1. -/
theorem survivor_diameter_of_block {a : ℕ → ℕ} {z y step width diameter : ℕ}
    (positive : 0 < step) (gap : Erdos687.Y z + 1 < step*(width+1))
    (aligned : ∀ u v, survivesThrough a z y u → survivesThrough a z y v → u < v →
      ∃ m : ℕ, v = u + step*m)
    (block : ∀ u, survivesThrough a z y u → ∃ j : ℕ, 1 ≤ j ∧ j ≤ diameter+1 ∧
      ∀ t : ℕ, j ≤ t → t < j+width → ¬ survivesThrough a z y (u+step*t)) :
    ∀ u v, survivesThrough a z y u → survivesThrough a z y v → u < v →
      v-u ≤ step*diameter := by
  intro u v hu hv uv
  obtain ⟨m, em⟩ := aligned u v hu hv uv
  by_cases short : m ≤ diameter
  · have hm := Nat.mul_le_mul_left step short
    omega
  obtain ⟨j, pos, bound, wall⟩ := block u hu
  have beyond : j+width ≤ m := by
    by_contra! before
    exact wall m (by omega) before (em ▸ hv)
  let offset := u+step*(j-1)
  have before : offset < v := by
    have lt := Nat.mul_lt_mul_of_pos_left (show j-1 < m by omega) positive
    dsimp [offset]
    omega
  obtain ⟨n, hn, on_, _, near⟩ := next_survivor_toward hv before
  have un : u < n := by dsimp [offset] at on_; omega
  obtain ⟨t, et⟩ := aligned u n hu hn un
  have jt : j ≤ t := by
    by_contra! small
    have mt := Nat.mul_le_mul_left step (show t ≤ j-1 by omega)
    dsimp [offset] at on_
    omega
  have stop : t < j+width := by
    by_contra! large
    have mt := Nat.mul_le_mul_left step large
    have eq : step*(j-1)+step*(width+1) = step*(j+width) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    dsimp [offset] at near on_
    omega
  exact False.elim (wall t jt stop (et ▸ hn))

private theorem normalize_row {q M : ℕ} (dvd : q ∣ M) (u step t : ℕ) :
    (u%M + (step%M)*t) % q = (u+step*t) % q :=
  (Nat.ModEq.of_dvd dvd (Nat.mod_modEq u M)).add
    (Nat.ModEq.mul_right t (Nat.ModEq.of_dvd dvd (Nat.mod_modEq step M)))

private def hits (t r3 r5 : ℕ) : Prop := t%3 = r3 ∨ t%5 = r5
private instance (t r3 r5 : ℕ) : Decidable (hits t r3 r5) :=
  inferInstanceAs (Decidable (t%3 = r3 ∨ t%5 = r5))

/-- With stride coprime to 15, each allowed starting point reaches a pair of
consecutive forbidden row indices within nine steps. The cases are a closed
finite statement on the 15 possible residues and the two forbidden classes. -/
private theorem double_barrier_table :
    ∀ i : Fin 15, ∀ d : Fin 15, d.val%3 ≠ 0 → d.val%5 ≠ 0 →
    ∀ r : Fin 3, ∀ s : Fin 5, ¬ hits i.val r.val s.val →
      ∃ j ∈ List.range 10, 1 ≤ j ∧
        hits (i.val+d.val*j) r.val s.val ∧ hits (i.val+d.val*(j+1)) r.val s.val := by
  decide +kernel

/-- All earlier surviving sites in a covered interval have diameter at most
16p under the six-times-prime threshold. The wheel for the moduli 3 and 5
has a component of diameter exactly eight row indices. -/
theorem survivor_diameter_six_times {x z p y : ℕ} (five : 5 ≤ z)
    (zp : z < p) (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q = p)
    (gap : Erdos687.Y z + 1 < 6*p) (a : ℕ → ℕ)
    (cover : ∀ n ∈ Finset.Icc 1 y, ∃ q ≤ x, q.Prime ∧ n ≡ a q [MOD q]) :
    ∀ u v, survivesThrough a z y u → survivesThrough a z y v → u < v → v-u ≤ 16*p := by
  have aligned : ∀ u v, survivesThrough a z y u → survivesThrough a z y v → u<v →
      ∃ m, v=u+(2*p)*m := by
    intro u v hu hv uv
    obtain ⟨m, hm⟩ := survivor_difference_dvd (by omega) zp prime only a cover hu hv uv
    exact ⟨m, by omega⟩
  have not_div {q : ℕ} (hq : q.Prime) (odd : q ≠ 2) (small : q < p) : ¬ q ∣ 2*p := by
    intro dv
    rcases hq.dvd_mul.mp dv with d | d
    · rcases (Nat.dvd_prime Nat.prime_two).mp d with one | two
      · exact hq.ne_one one
      · exact odd two
    · rcases (Nat.dvd_prime prime).mp d with one | same
      · exact hq.ne_one one
      · omega
  let d : Fin 15 := ⟨(2*p)%15, Nat.mod_lt _ (by decide)⟩
  have d3 : d.val%3 ≠ 0 := by
    intro zero
    apply not_div Nat.prime_three (by decide) (by omega)
    apply Nat.dvd_of_mod_eq_zero
    have eq : d.val%3 = (2*p)%3 := Nat.ModEq.of_dvd (by decide : 3 ∣ 15) (Nat.mod_modEq (2*p) 15)
    exact eq.symm.trans zero
  have d5 : d.val%5 ≠ 0 := by
    intro zero
    apply not_div (by decide : Nat.Prime 5) (by decide) (by omega)
    apply Nat.dvd_of_mod_eq_zero
    have eq : d.val%5 = (2*p)%5 := Nat.ModEq.of_dvd (by decide : 5 ∣ 15) (Nat.mod_modEq (2*p) 15)
    exact eq.symm.trans zero
  have wall : ∀ u, survivesThrough a z y u → ∃ j : ℕ, 1 ≤ j ∧ j ≤ 8+1 ∧
      ∀ t : ℕ, j ≤ t → t < j+2 → ¬ survivesThrough a z y (u+(2*p)*t) := by
    intro u hu
    let i : Fin 15 := ⟨u%15, Nat.mod_lt _ (by decide)⟩
    let r : Fin 3 := ⟨a 3%3, Nat.mod_lt _ (by decide)⟩
    let s : Fin 5 := ⟨a 5%5, Nat.mod_lt _ (by decide)⟩
    have initial : ¬ hits i.val r.val s.val := by
      intro h
      rcases h with h | h
      · have red : i.val%3 = u%3 := Nat.ModEq.of_dvd (by decide : 3 ∣ 15) (Nat.mod_modEq u 15)
        exact hu.2 ⟨3,by omega,Nat.prime_three,red.symm.trans h⟩
      · have red : i.val%5 = u%5 := Nat.ModEq.of_dvd (by decide : 5 ∣ 15) (Nat.mod_modEq u 15)
        exact hu.2 ⟨5,by omega,by decide,red.symm.trans h⟩
    obtain ⟨j, range, pos, first, second⟩ := double_barrier_table i d d3 d5 r s initial
    have jlt := List.mem_range.mp range
    refine ⟨j,pos,by omega,?_⟩
    intro t lo hi ht
    have bad : hits (i.val+d.val*t) r.val s.val := by
      rcases show t=j ∨ t=j+1 by omega with e | e
      · simpa only [e] using first
      · simpa only [e] using second
    rcases bad with h | h
    · exact ht.2 ⟨3,by omega,Nat.prime_three,
        (normalize_row (by decide : 3 ∣ 15) u (2*p) t).symm.trans h⟩
    · exact ht.2 ⟨5,by omega,by decide,
        (normalize_row (by decide : 5 ∣ 15) u (2*p) t).symm.trans h⟩
  intro u v hu hv uv
  have bound := survivor_diameter_of_block (width := 2) (diameter := 8)
    (show 0 < 2*p by omega) (by omega) aligned wall u v hu hv uv
  omega

theorem next_prime_bound_six_times {x z p : ℕ} (five : 5 ≤ z)
    (zp : z < p) (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q = p)
    (gap : Erdos687.Y z + 1 < 6*p) :
    Erdos687.Y x < 2*(Erdos687.Y z + 1) + 16*p := by
  let G := Erdos687.Y z + 1
  apply Y_lt_of_noncover
  rintro ⟨a, full⟩
  obtain ⟨u, up, ub, mu⟩ := next_survivor a z 0
  obtain ⟨v, vp, vb, mv⟩ := next_survivor a z (G+16*p)
  change u ≤ 0+G at ub
  change v ≤ G+16*p+G at vb
  have hu : survivesThrough a z (2*G+16*p) u :=
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, mu⟩
  have hv : survivesThrough a z (2*G+16*p) v :=
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, mv⟩
  have limit := survivor_diameter_six_times five zp prime only gap a full u v hu hv (by omega)
  omega

#print axioms survivor_diameter_of_block
#print axioms survivor_diameter_six_times
#print axioms next_prime_bound_six_times

end Fleet687.Progression
