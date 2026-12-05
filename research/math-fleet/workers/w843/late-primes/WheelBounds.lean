import PacketTransfer

/-! Exact cyclic wheel barriers inside any one-prime extension of the canonical sieve. -/

namespace Fleet687.Progression

/-- From every unit in a wheel, within the stated distance there is a block
of width consecutive nonunits. The quantifiers all range over explicit finite types. -/
def WheelBlocks (S : Finset ℕ) (width diameter : ℕ) : Prop :=
  ∀ h : Fin (∏ q ∈ S, q), (∀ q ∈ S, ¬ q ∣ h.val) →
    ∃ j ∈ Finset.Icc 1 (diameter+1), ∀ t : Fin width, ∃ q ∈ S, q ∣ h.val+j+t.val

theorem wheel_block_in_sieve {S : Finset ℕ} {z y step width diameter : ℕ}
    (small : ∀ q ∈ S, q ≤ z) (primes : ∀ q ∈ S, q.Prime)
    (cop : (∏ q ∈ S, q).Coprime step) (wheel : WheelBlocks S width diameter)
    (a : ℕ → ℕ) (u : ℕ) (old : survivesThrough a z y u) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ diameter+1 ∧
      ∀ t : ℕ, j ≤ t → t < j+width → ¬ survivesThrough a z y (u+step*t) := by
  classical
  let M := ∏ q ∈ S, q
  have positive : 0 < M := Finset.prod_pos fun q hq => (primes q hq).pos
  have nonzero : ∀ q ∈ S, (fun v : ℕ => v) q ≠ 0 := fun q hq => (primes q hq).ne_zero
  have pairwise : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime fun q : ℕ => q) :=
    fun q hq p hp neq => (Nat.coprime_primes (primes q hq) (primes p hp)).mpr neq
  let A := Nat.chineseRemainderOfFinset a (fun q => q) S nonzero pairwise
  obtain ⟨origin, origin_pos, origin_le, origin_hit⟩ := affine_row_surjective positive cop u (A : ℕ) 0
  simp only [Nat.add_zero] at origin_hit
  let h : Fin M := ⟨M-origin, by omega⟩
  have complete : h.val+origin=M := by change M-origin+origin=M; omega
  have to_sieve {q t : ℕ} (hq : q ∈ S) (div : q ∣ h.val+t) :
      u+step*t ≡ a q [MOD q] := by
    have qM : q ∣ M := Finset.dvd_prod_of_mem (fun n : ℕ => n) hq
    have end_zero : h.val+origin ≡ 0 [MOD q] := by
      rw [complete]
      exact Nat.modEq_zero_iff_dvd.mpr qM
    have equal := (Nat.modEq_zero_iff_dvd.mpr div).trans end_zero.symm
    have scaled := Nat.ModEq.mul_left step (Nat.ModEq.add_left_cancel' h.val equal)
    exact (scaled.add_left u).trans ((Nat.ModEq.of_dvd qM origin_hit).trans (A.2 q hq))
  have unit : ∀ q ∈ S, ¬ q ∣ h.val := by
    intro q hq divis
    have e := to_sieve (t := 0) hq (by simpa only [Nat.add_zero] using divis)
    exact old.2 ⟨q, small q hq, primes q hq, by simpa using e⟩
  obtain ⟨j, range, window⟩ := wheel h unit
  obtain ⟨jpos,jle⟩ := Finset.mem_Icc.mp range
  refine ⟨j,jpos,jle,?_⟩
  intro t lo hi site
  let i : Fin width := ⟨t-j, by omega⟩
  obtain ⟨q, hq, div⟩ := window i
  have same : h.val+j+i.val=h.val+t := by dsimp [i]; omega
  rw [same] at div
  exact site.2 ⟨q, small q hq, primes q hq, to_sieve hq div⟩

theorem next_prime_bound_of_wheel {x z p width diameter : ℕ} {S : Finset ℕ}
    (two : 2 ≤ z) (zp : z < p) (prime : p.Prime)
    (only : ∀ q ≤ x, q.Prime → z < q → q = p)
    (small : ∀ q ∈ S, q ≤ z) (primes : ∀ q ∈ S, q.Prime)
    (cop : (∏ q ∈ S, q).Coprime (2*p)) (wheel : WheelBlocks S width diameter)
    (gap : Erdos687.Y z+1 < (2*p)*(width+1)) :
    Erdos687.Y x < 2*(Erdos687.Y z+1)+(2*p)*diameter := by
  let G := Erdos687.Y z+1
  let y := 2*G+(2*p)*diameter
  apply Y_lt_of_noncover
  rintro ⟨a, full⟩
  have aligned : ∀ u v, survivesThrough a z y u → survivesThrough a z y v → u<v →
      ∃ m, v=u+(2*p)*m := by
    intro u v hu hv uv
    obtain ⟨m,hm⟩ := survivor_difference_dvd two zp prime only a full hu hv uv
    exact ⟨m,by omega⟩
  have wall := fun u (hu : survivesThrough a z y u) => wheel_block_in_sieve small primes cop wheel a u hu
  obtain ⟨u, up, ub, mu⟩ := next_survivor a z 0
  obtain ⟨v, vp, vb, mv⟩ := next_survivor a z (G+(2*p)*diameter)
  change u ≤ 0+G at ub
  change v ≤ G+(2*p)*diameter+G at vb
  have hu : survivesThrough a z y u :=
    ⟨Finset.mem_Icc.mpr ⟨by omega,by dsimp [y]; omega⟩,mu⟩
  have hv : survivesThrough a z y v :=
    ⟨Finset.mem_Icc.mpr ⟨by omega,by dsimp [y]; omega⟩,mv⟩
  have limit := survivor_diameter_of_block (width := width) (diameter := diameter)
    (show 0 < 2*p by omega) gap aligned wall u v hu hv (by omega)
  omega

set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

def wheel105 : Finset ℕ := {3,5,7}

theorem width_three : WheelBlocks wheel105 3 39 := by
  unfold WheelBlocks
  decide +kernel
theorem width_four : WheelBlocks wheel105 4 94 := by
  unfold WheelBlocks
  decide +kernel

private theorem wheel105_bound {x z p width diameter : ℕ} (seven : 7 ≤ z) (zp : z < p)
    (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q = p)
    (wheel : WheelBlocks wheel105 width diameter) (gap : Erdos687.Y z+1 < (2*p)*(width+1)) :
    Erdos687.Y x < 2*(Erdos687.Y z+1)+(2*p)*diameter := by
  have c3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three prime).mpr (by omega)
  have c5 : Nat.Coprime 5 p := (Nat.coprime_primes (by decide : Nat.Prime 5) prime).mpr (by omega)
  have c7 : Nat.Coprime 7 p := (Nat.coprime_primes (by decide : Nat.Prime 7) prime).mpr (by omega)
  have c105 : Nat.Coprime 105 p := (c3.mul_left c5).mul_left c7
  have cop : (∏ q ∈ wheel105, q).Coprime (2*p) := by
    change Nat.Coprime 105 (2*p)
    exact (show Nat.Coprime 105 2 by decide).mul_right c105
  have small : ∀ q ∈ wheel105, q ≤ z := by
    intro q hq
    simp only [wheel105, Finset.mem_insert, Finset.mem_singleton] at hq
    omega
  exact next_prime_bound_of_wheel (by omega) zp prime only small (by decide) cop wheel gap

theorem next_prime_bound_eight_times {x z p : ℕ} (seven : 7 ≤ z) (zp : z < p)
    (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q = p)
    (gap : Erdos687.Y z+1 < 8*p) : Erdos687.Y x < 2*(Erdos687.Y z+1)+78*p := by
  have h := wheel105_bound seven zp prime only width_three (by omega)
  omega

theorem next_prime_bound_ten_times {x z p : ℕ} (seven : 7 ≤ z) (zp : z < p)
    (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q = p)
    (gap : Erdos687.Y z+1 < 10*p) : Erdos687.Y x < 2*(Erdos687.Y z+1)+188*p := by
  have h := wheel105_bound seven zp prime only width_four (by omega)
  omega

#print axioms wheel_block_in_sieve
#print axioms next_prime_bound_of_wheel
#print axioms width_three
#print axioms width_four
#print axioms next_prime_bound_eight_times
#print axioms next_prime_bound_ten_times

end Fleet687.Progression
