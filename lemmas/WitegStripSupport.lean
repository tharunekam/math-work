module

public import Mathlib.Data.Nat.Factorization.Basic

/-! The stripped successor used by the residual donor ledger is the result of
removing the 2-part, the w-part, and then the z-part. This is definitionally
the value of OrdinaryProduct.strip. The remaining factor is one exactly at
the terminal donors in the finite-abundance calculation. -/

public section

namespace WitegStripSupport

noncomputable abbrev residual (w z n : ℕ) := ordCompl[z] (ordCompl[w] (ordCompl[2] n))

private theorem outside_dvd {q n w z : ℕ} (prime : q.Prime) (hw : w.Prime) (hz : z.Prime)
    (q2 : q ≠ 2) (qw : q ≠ w) (qz : q ≠ z) (dv : q ∣ n) :
    q ∣ residual w z n := by
  have avoids {r : ℕ} (pr : r.Prime) (ne : q ≠ r) : ¬r ∣ q :=
    fun h => ne ((Nat.prime_dvd_prime_iff_eq pr prime).mp h).symm
  exact Nat.dvd_ordCompl_of_dvd_not_dvd
    (Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_ordCompl_of_dvd_not_dvd dv
      (avoids Nat.prime_two q2)) (avoids hw qw)) (avoids hz qz)

/-- No distinctness assumptions are needed to recognize a terminal. -/
theorem residual_one_iff {n w z : ℕ} (hn : n ≠ 0) (hw : w.Prime) (hz : z.Prime) :
    residual w z n = 1 ↔ n.primeFactors ⊆ ({2,w,z} : Finset ℕ) := by
  let a := ordCompl[2] n
  let b := ordCompl[w] a
  have ha : a ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  have hb : b ≠ 0 := (Nat.ordCompl_pos w ha).ne'
  have intoB : residual w z n ∣ b := Nat.ordCompl_dvd b z
  have intoA : b ∣ a := Nat.ordCompl_dvd a w
  have intoN : a ∣ n := Nat.ordCompl_dvd n 2
  constructor
  · intro one q hq
    by_contra h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    have div := outside_dvd (Nat.prime_of_mem_primeFactors hq) hw hz h.1 h.2.1 h.2.2
      (Nat.dvd_of_mem_primeFactors hq)
    rw [one] at div
    exact (Nat.prime_of_mem_primeFactors hq).ne_one (Nat.eq_one_of_dvd_one div)
  · intro supported
    by_contra notOne
    let q := (residual w z n).minFac
    have prime : q.Prime := Nat.minFac_prime notOne
    have dq : q ∣ residual w z n := Nat.minFac_dvd _
    have cb := dvd_trans dq intoB
    have ca := dvd_trans cb intoA
    have member := supported (Nat.mem_primeFactors.mpr ⟨prime, dvd_trans ca intoN, hn⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with eq | eq | eq
    · exact Nat.not_dvd_ordCompl Nat.prime_two hn ((congrArg (fun t => t ∣ a) eq).mp ca)
    · exact Nat.not_dvd_ordCompl hw ha ((congrArg (fun t => t ∣ b) eq).mp cb)
    · exact Nat.not_dvd_ordCompl hz hb ((congrArg (fun t => t ∣ residual w z n) eq).mp dq)

/-- The exponents are those of the original successor, even though the
cofactors are formed in order. Its entire odd part is recovered. -/
theorem split_successor {p w z : ℕ} (hw2 : w ≠ 2) (hz2 : z ≠ 2) (hzw : z ≠ w)
    (evenSucc : 2 ∣ p+1) :
    let n := p+1
    let k := n.factorization 2
    let i := n.factorization w
    let j := n.factorization z
    0 < k ∧ (w^i * (z^j * residual w z n)) % 2 = 1 ∧
      n = 2^k * (w^i * (z^j * residual w z n)) := by
  dsimp only
  let n := p+1
  let a := ordCompl[2] n
  let b := ordCompl[w] a
  have hn : n ≠ 0 := Nat.succ_ne_zero p
  have f2 : n = 2^n.factorization 2 * a := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have fw : a = w^n.factorization w * b := by
    have e := (Nat.ordProj_mul_ordCompl_eq_self a w).symm
    have same : a.factorization w = n.factorization w := by
      change (ordCompl[2] n).factorization w = _
      rw [Nat.factorization_ordCompl, Finsupp.erase_ne hw2]
    exact e.trans (congrArg (fun t => w^t * b) same)
  have fz : b = z^n.factorization z * residual w z n := by
    have e := (Nat.ordProj_mul_ordCompl_eq_self b z).symm
    have same : b.factorization z = n.factorization z := by
      change (ordCompl[w] (ordCompl[2] n)).factorization z = _
      rw [Nat.factorization_ordCompl,Finsupp.erase_ne hzw,Nat.factorization_ordCompl,Finsupp.erase_ne hz2]
    exact e.trans (congrArg (fun t => z^t * residual w z n) same)
  have tail := fw.trans (congrArg (fun t => w^n.factorization w * t) fz)
  have odd : a % 2 = 1 := by
    have h : a % 2 ≠ 0 := fun zero => (Nat.not_dvd_ordCompl Nat.prime_two hn) (Nat.dvd_of_mod_eq_zero zero)
    omega
  exact ⟨Nat.prime_two.factorization_pos_of_dvd hn evenSucc, (congrArg (· % 2) tail).symm.trans odd,
    f2.trans (congrArg (fun t => 2^n.factorization 2 * t) tail)⟩

#print axioms residual_one_iff
#print axioms split_successor

end WitegStripSupport
