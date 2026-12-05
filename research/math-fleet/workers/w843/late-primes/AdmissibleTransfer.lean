import Component
import PacketTransfer

/-!
A finite classification of bounded-gap admissible tuples gives a one-prime
recurrence for the canonical Erdős 687 Jacobsthal covering function.
-/

namespace Fleet687.Progression

open Fleet687.Component

/-- Within a covered interval an old survivor can reach any later old survivor
by increasing row indices with bounded successive differences. -/
theorem survivor_row_walk {a : ℕ → ℕ} {z y u v step width : ℕ}
    (gap : Erdos687.Y z+1 < step*(width+1))
    (hu : survivesThrough a z y u) (hv : survivesThrough a z y v) (uv : u < v)
    (aligned : ∀ n, survivesThrough a z y n → u < n → ∃ j, n=u+step*j) :
    ∃ tail : List ℕ, Walk width 0 tail ∧
      (∀ j ∈ 0::tail, survivesThrough a z y (u+step*j)) ∧
      ∃ e ∈ 0::tail, v=u+step*e := by
  let path (i : ℕ) : Prop := ∃ tail : List ℕ, Walk width i tail ∧
    (∀ j ∈ i::tail, survivesThrough a z y (u+step*j)) ∧
    ∃ e ∈ i::tail, v=u+step*e
  have go (fuel : ℕ) : ∀ i : ℕ, survivesThrough a z y (u+step*i) →
      u+step*i ≤ v → v-(u+step*i)=fuel → path i := by
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
      intro i hi before distance
      by_cases reached : u+step*i=v
      · refine ⟨[], trivial, ?_, i, by simp, reached.symm⟩
        intro j hj
        have eq : j=i := by simpa using hj
        simpa only [eq] using hi
      · obtain ⟨n, hn, advance, limit, short⟩ := next_survivor_toward hv
          (show u+step*i < v by omega)
        obtain ⟨j, nj⟩ := aligned n hn (by omega)
        have ij : i < j := by
          by_contra! bad
          have reverse := Nat.mul_le_mul_left step bad
          omega
        have small : j-i ≤ width := by
          by_contra! bad
          have bound := Nat.mul_le_mul_left step (show i+(width+1) ≤ j by omega)
          rw [Nat.mul_add] at bound
          omega
        obtain ⟨tail, walk, on, e, member, endpoint⟩ :=
          ih (v-n) (by omega) j (nj ▸ hn) (by omega) (by omega)
        refine ⟨j::tail, ⟨ij, small, walk⟩, ?_, e, List.mem_cons_of_mem i member, endpoint⟩
        intro t ht
        rcases List.mem_cons.mp ht with eq | later
        · simpa only [eq] using hi
        · exact on t later
  exact go (v-u) 0 (by simpa using hu) (by simpa using uv.le) (by simp)

/-- Each old odd prime deals out one forbidden residue of the row index. -/
theorem sieve_row_admissible {a : ℕ → ℕ} {z y u step : ℕ} {row moduli : List ℕ}
    (on : ∀ j ∈ row, survivesThrough a z y (u+step*j))
    (small : ∀ q ∈ moduli, q ≤ z) (prime : ∀ q ∈ moduli, q.Prime)
    (cop : ∀ q ∈ moduli, q.Coprime step) : Admissible moduli row := by
  intro q hq
  have positive := (prime q hq).pos
  obtain ⟨r, _, _, hit⟩ := affine_row_surjective positive (cop q hq) u (a q) 0
  simp only [Nat.add_zero] at hit
  refine ⟨⟨r%q, Nat.mod_lt r positive⟩, ?_⟩
  intro j hj same
  have equal : j ≡ r [MOD q] := same
  have agrees := (Nat.ModEq.mul_left step equal).add_left u
  exact (on j hj).2 ⟨q, small q hq, prime q hq, agrees.trans hit⟩

/-- If every admissible row-index chain with jumps at most `width` has
diameter at most `diameter`, then adding a single large prime can increase
the largest covering interval only by the explicit quantity below. -/
theorem next_prime_bound_of_admissible {x z p width diameter : ℕ} {moduli : List ℕ}
    (two : 2 ≤ z) (zp : z < p) (prime : p.Prime)
    (only : ∀ q ≤ x, q.Prime → z < q → q=p)
    (old : ∀ q ∈ moduli, q ≤ z ∧ q.Prime ∧ q ≠ 2)
    (sharp : ∀ {i : ℕ} {tail : List ℕ}, Walk width i tail → Admissible moduli (i::tail) →
      ∀ n ∈ i::tail, n-i ≤ diameter)
    (gap : Erdos687.Y z+1 < (2*p)*(width+1)) :
    Erdos687.Y x < 2*(Erdos687.Y z+1)+(2*p)*diameter := by
  let G := Erdos687.Y z+1
  let y := 2*G+(2*p)*diameter
  apply Y_lt_of_noncover
  rintro ⟨a, full⟩
  obtain ⟨u, up, ub, mu⟩ := next_survivor a z 0
  obtain ⟨v, vp, vb, mv⟩ := next_survivor a z (G+(2*p)*diameter)
  change u ≤ 0+G at ub
  change v ≤ G+(2*p)*diameter+G at vb
  have hu : survivesThrough a z y u :=
    ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [y]; omega⟩, mu⟩
  have hv : survivesThrough a z y v :=
    ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [y]; omega⟩, mv⟩
  have aligned (n : ℕ) (hn : survivesThrough a z y n) (un : u<n) :
      ∃ j, n=u+(2*p)*j := by
    obtain ⟨j, eq⟩ := survivor_difference_dvd two zp prime only a full hu hn un
    exact ⟨j, by omega⟩
  obtain ⟨tail, walk, on, e, member, endpoint⟩ :=
    survivor_row_walk gap hu hv (by omega) aligned
  have cop (q : ℕ) (hq : q ∈ moduli) : q.Coprime (2*p) := by
    obtain ⟨small, oddPrime, odd⟩ := old q hq
    exact ((Nat.coprime_primes oddPrime Nat.prime_two).mpr odd).mul_right
      ((Nat.coprime_primes oddPrime prime).mpr (by omega))
  have admissible := sieve_row_admissible on (fun q hq => (old q hq).1)
    (fun q hq => (old q hq).2.1) cop
  have spread := sharp walk admissible e member
  have scaled := Nat.mul_le_mul_left (2*p) (show e ≤ diameter by simpa using spread)
  omega

#print axioms survivor_row_walk
#print axioms sieve_row_admissible
#print axioms next_prime_bound_of_admissible

end Fleet687.Progression
