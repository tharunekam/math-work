import WheelComponent
import Mathlib.Data.Nat.ChineseRemainder

/-! Transfer a covered interval of row indices through an arbitrary finite old sieve. -/

namespace Fleet687.Progression

/-- A full period with coprime stride reaches every target residue, from every offset. -/
theorem affine_row_surjective {M step : ℕ} (positive : 0 < M) (cop : M.Coprime step)
    (u target shift : ℕ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧ u+step*(j+shift) ≡ target [MOD M] := by
  let row (i : Fin M) : Fin M := ⟨(u+(i.val+shift)*step)%M, Nat.mod_lt _ positive⟩
  have injective : Function.Injective row := by
    intro i j equal
    have h : u+(i.val+shift)*step ≡ u+(j.val+shift)*step [MOD M] := congrArg Fin.val equal
    have scaled := Nat.ModEq.add_left_cancel' u h
    have move := Nat.ModEq.cancel_right_of_coprime cop.gcd_eq_one scaled
    have ix := Nat.ModEq.add_right_cancel' shift move
    apply Fin.ext
    change i.val%M = j.val%M at ix
    simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using ix
  obtain ⟨i, eq⟩ := (Finite.injective_iff_surjective.mp injective)
    (⟨target%M, Nat.mod_lt _ positive⟩ : Fin M)
  have hit : u+(i.val+shift)*step ≡ target [MOD M] := congrArg Fin.val eq
  by_cases zero : i.val = 0
  · refine ⟨M, positive, le_rfl, ?_⟩
    have replace : M ≡ i.val [MOD M] := by change M%M = i.val%M; simp [zero]
    have moved := Nat.ModEq.add_left u (Nat.ModEq.mul_right step (replace.add_right shift))
    simpa only [Nat.mul_comm step (M+shift)] using moved.trans hit
  · exact ⟨i.val, by omega, i.isLt.le, by simpa only [Nat.mul_comm step (i.val+shift)] using hit⟩

/-- A certificate that small odd primes can cover a block of row indices
can be translated to any starting point and every coprime stride. -/
theorem translate_sieve_packet {S : Finset ℕ} {width step : ℕ}
    (primes : ∀ q ∈ S, q.Prime) (cop : (∏ q ∈ S, q).Coprime step)
    (b : ℕ → ℕ) (packet : ∀ t < width, ∃ q ∈ S, t ≡ b q [MOD q])
    (a : ℕ → ℕ) (u : ℕ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ (∏ q ∈ S, q) ∧
      ∀ t < width, ∃ q ∈ S, u+step*(j+t) ≡ a q [MOD q] := by
  classical
  let M := ∏ q ∈ S, q
  have positive : 0 < M := Finset.prod_pos fun q hq => (primes q hq).pos
  have nonzero : ∀ q ∈ S, (fun v : ℕ => v) q ≠ 0 := fun q hq => (primes q hq).ne_zero
  have pairwise : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime fun q : ℕ => q) :=
    fun q hq p hp neq => (Nat.coprime_primes (primes q hq) (primes p hp)).mpr neq
  let A := Nat.chineseRemainderOfFinset a (fun q => q) S nonzero pairwise
  let B := Nat.chineseRemainderOfFinset b (fun q => q) S nonzero pairwise
  obtain ⟨j, pos, bound, uniform⟩ := affine_row_surjective positive cop u (A : ℕ) (B : ℕ)
  refine ⟨j, pos, bound, ?_⟩
  intro t short
  obtain ⟨q, hq, covered⟩ := packet t short
  have qM : q ∣ M := Finset.dvd_prod_of_mem (fun n : ℕ => n) hq
  have index : t ≡ (B : ℕ) [MOD q] := covered.trans (B.2 q hq).symm
  have aligned := Nat.ModEq.add_left u (Nat.ModEq.mul_left step (index.add_left j))
  exact ⟨q, hq, aligned.trans ((Nat.ModEq.of_dvd qM uniform).trans (A.2 q hq))⟩

/-- A finite covering packet gives an unconditional one-prime upper bound whenever
the old gap is smaller than one more row step than the packet's length. -/
theorem next_prime_bound_of_packet {x z p width : ℕ} {S : Finset ℕ} (two : 2 ≤ z)
    (zp : z < p) (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q = p)
    (small : ∀ q ∈ S, q ≤ z) (primes : ∀ q ∈ S, q.Prime)
    (cop : (∏ q ∈ S, q).Coprime (2*p)) (b : ℕ → ℕ)
    (packet : ∀ t < width, ∃ q ∈ S, t ≡ b q [MOD q])
    (gap : Erdos687.Y z + 1 < (2*p)*(width+1)) :
    Erdos687.Y x < 2*(Erdos687.Y z+1) + (2*p)*((∏ q ∈ S, q)-width-1) := by
  let G := Erdos687.Y z+1
  let M := ∏ q ∈ S, q
  let D := M-width-1
  apply Y_lt_of_noncover
  rintro ⟨a, full⟩
  let y := 2*G + (2*p)*D
  have aligned : ∀ u v, survivesThrough a z y u → survivesThrough a z y v → u<v →
      ∃ m, v=u+(2*p)*m := by
    intro u v hu hv uv
    obtain ⟨m, hm⟩ := survivor_difference_dvd two zp prime only a full hu hv uv
    exact ⟨m, by omega⟩
  have wall : ∀ u, survivesThrough a z y u → ∃ j : ℕ, 1 ≤ j ∧ j ≤ D+1 ∧
      ∀ t : ℕ, j ≤ t → t < j+width → ¬ survivesThrough a z y (u+(2*p)*t) := by
    intro u hu
    obtain ⟨j,pos,bound,hits⟩ := translate_sieve_packet primes cop b packet a u
    change j ≤ M at bound
    have end_le : j+width ≤ M := by
      by_contra! long
      obtain ⟨q, hq, hit⟩ := hits (M-j) (by omega)
      have qM : q ∣ M := Finset.dvd_prod_of_mem (fun n : ℕ => n) hq
      have multiple : q ∣ (2*p)*M := dvd_mul_of_dvd_right qM _
      have wrapped : u+(2*p)*M ≡ u [MOD q] := by
        simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr multiple).add_left u
      have at_end : j+(M-j)=M := by omega
      rw [at_end] at hit
      exact hu.2 ⟨q,small q hq,primes q hq,wrapped.symm.trans hit⟩
    refine ⟨j,pos,by dsimp [D]; omega,?_⟩
    intro t lo hi ht
    obtain ⟨q, hq, hit⟩ := hits (t-j) (by omega)
    have shifted : j+(t-j)=t := by omega
    rw [shifted] at hit
    exact ht.2 ⟨q,small q hq,primes q hq,hit⟩
  obtain ⟨u, up, ub, mu⟩ := next_survivor a z 0
  obtain ⟨v, vp, vb, mv⟩ := next_survivor a z (G+(2*p)*D)
  change u ≤ 0+G at ub
  change v ≤ G+(2*p)*D+G at vb
  have hu : survivesThrough a z y u :=
    ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [y]; omega⟩, mu⟩
  have hv : survivesThrough a z y v :=
    ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [y]; omega⟩, mv⟩
  have limit := survivor_diameter_of_block (width := width) (diameter := D)
    (show 0 < 2*p by omega) gap aligned wall u v hu hv (by omega)
  omega

#print axioms affine_row_surjective
#print axioms translate_sieve_packet
#print axioms next_prime_bound_of_packet

end Fleet687.Progression
