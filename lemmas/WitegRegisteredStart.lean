import Mathlib.Tactic.NormNum.Prime
import RegisteredBridge
import WitegOrdinaryCapacity
import WitegPrimeFilter
import WitegSaturatedLedger
import Mathlib.Data.Finset.Sort

/-! Initial state of the even-base abundance search under the registered H3
hypotheses. Its pending list is every remaining ordinary prime of n in
increasing order, and the three tags are the unspent forced small primes. -/

namespace WitegRegisteredStart

open Finset

def tags : List ℕ := [31,223,607]

noncomputable def remaining (n w z : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => p ∉ ({z,w} : Finset ℕ)) \ OrdinaryProduct.known

noncomputable def pending (n w z : ℕ) : List ℕ := (remaining n w z).sort

private theorem tag_facts {q : ℕ} (h : q ∈ tags) : q.Prime ∧ 31 ≤ q ∧ q ≤ 607 := by
  simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> exact ⟨by norm_num1, by decide, by decide⟩

private theorem sorted_product (S : Finset ℕ) (f : ℕ → ℕ) :
    (S.sort.map f).prod = ∏ p ∈ S, f p := by
  simpa only [Finset.sort_toFinset] using (List.prod_toFinset f (S.sort_nodup (· ≤ ·))).symm

/-- All ordinary-prime prerequisites of the search at L=2048 are consequences
of the familiar H3 hypotheses. Every future donor passes the actual
Fermat-and-saturation predicate used by the six slabs. -/
theorem initial_state {n w z : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (wlo : 2100 ≤ w) (whi : w ≤ 24989) (zlo : 54525953 ≤ z)
    (forced : ∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n)
    (small : ∀ q, q.Prime → q ∣ n → q < 2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (binary : 128 ≤ padicValNat 2 n) :
    let Q := pending n w z
    Q.SortedLT ∧ (tags ++ Q).Nodup ∧
    (∀ q ∈ tags ++ Q, q.Prime ∧ 31 ≤ q) ∧
    (Q.map (fun p => OrdinaryProduct.strip w z (p+1))).prod ∣ tags.prod * Q.prod ∧
    ∀ p ∈ Q, 2100 ≤ p ∧ 2 ∣ p+1 ∧ p ≠ w ∧ p ≠ z ∧
      WitegDonorFilter.permitted w p = true := by
  let Q := pending n w z
  let d (p : ℕ) := OrdinaryProduct.strip w z (p+1)
  obtain ⟨hw,hw2,_⟩ := (rep w).mpr (Or.inl rfl)
  obtain ⟨hz,hz2,_⟩ := (rep z).mpr (Or.inr rfl)
  have hzw : z ≠ w := by omega
  have actual {p : ℕ} (hp : p ∈ Q) : p.Prime ∧ 2100 ≤ p ∧ p ≠ w ∧ p ≠ z ∧ 2 ∣ p+1 := by
    have mem : p ∈ remaining n w z := (Finset.mem_sort (· ≤ ·)).mp hp
    obtain ⟨inside, fresh⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨erased,other⟩ := Finset.mem_filter.mp inside
    have member := Finset.mem_of_mem_erase erased
    have prime := Nat.prime_of_mem_primeFactors member
    have ne2 := Finset.ne_of_mem_erase erased
    have excluded : p ≠ z ∧ p ≠ w := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using other
    have lower : 2100 ≤ p := by
      by_contra h
      obtain is2 | hsmall := small p prime (Nat.dvd_of_mem_primeFactors member) (by omega)
      · exact ne2 is2
      · exact fresh (by simpa only [OrdinaryProduct.known,Finset.mem_insert,Finset.mem_singleton] using hsmall)
    obtain ⟨b,odd⟩ := prime.odd_of_ne_two ne2
    exact ⟨prime,lower,excluded.2,excluded.1,⟨b+1, by omega⟩⟩
  have pool (p : ℕ) (hp : p ∈ tags ++ Q) : p.Prime ∧ 31 ≤ p := by
    rcases List.mem_append.mp hp with ht|hq
    · exact ⟨(tag_facts ht).1,(tag_facts ht).2.1⟩
    · exact ⟨(actual hq).1, (by decide : 31 ≤ 2100).trans (actual hq).2.1⟩
  have distinct : (tags ++ Q).Nodup := by
    refine List.nodup_append.mpr ⟨by decide, (remaining n w z).sort_nodup (· ≤ ·), ?_⟩
    intro p hp q hq
    have := (tag_facts hp).2.2
    have := (actual hq).2.1
    omega
  have ledger : (Q.map d).prod ∣ tags.prod * Q.prod := by
    have reg := OrdinaryProduct.from_registered unit rep wlo whi zlo forced binary
    have own : (Q.map d).prod = ∏ p ∈ remaining n w z, d p := sorted_product _ _
    have primes : Q.prod = ∏ p ∈ remaining n w z, p := by
      simpa only [Q,pending,List.map_id_fun,id_eq] using sorted_product (remaining n w z) id
    rw [own,primes]
    exact reg
  refine ⟨(remaining n w z).sortedLT_sort,distinct,pool,ledger,?_⟩
  intro p hp
  obtain ⟨hprime,lower,pw,pz,even⟩ := actual hp
  refine ⟨lower,even,pw,pz,WitegPrimeFilter.permitted_prime hprime lower pw ?_⟩
  intro r hr
  have rvals : r=3 ∨ r=5 ∨ r=7 ∨ r=19 := by simpa using hr
  have rb : 1 < r ∧ r < 31 ∧ Nat.Coprime r 2 := by
    rcases rvals with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨_,_,form⟩ := WitegStripSupport.split_successor hw2 hz2 hzw even
  refine WitegSaturatedLedger.no_small_divisor rb.1 rb.2.1 rb.2.2
    (w := w) (z := z) (tags := tags) (pending := Q) (d := d)
    (k := (p+1).factorization 2) (i := (p+1).factorization w) (j := (p+1).factorization z)
    ?_ ?_ ?_ ?_ ledger hp ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> omega
  · intro q hq t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact (Nat.dvd_prime hw).mp
    · exact (Nat.dvd_prime hz).mp
  · exact fun q hq => (pool q hq).2
  · exact fun q hq t => (Nat.dvd_prime (pool q hq).1).mp
  · simpa only [d,OrdinaryProduct.strip,MonoidHom.comp_apply,
      OrdinaryProduct.removePrime,WitegStripSupport.residual,Nat.mul_assoc] using form

#print axioms initial_state
end WitegRegisteredStart
