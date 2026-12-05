import ModularGapArithmetic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

namespace A154258.ModularGap.Arithmetic

open Nat

noncomputable def fiber (q a m : ℕ) (x : ZMod q) : Finset ℕ := by
  classical
  exact (Finset.range m).filter fun j => (fib (a + 6*j) : ZMod q) = x

/-- Each prime excludes at most two ordinary indices in one admissible block. -/
theorem fiber_card_le_two {q l : ℕ} [Fact q.Prime]
    (hl : l.Prime) (hsix : 6 < l) (rank : ∀ d, q ∣ fib d → l ∣ d)
    (a m : ℕ) (hml : m ≤ l) (x : ZMod q) : (fiber q a m x).card ≤ 2 := by
  classical
  by_contra hlarge
  have hlt : 2 < (fiber q a m x).card := by omega
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp hlt
  have uniqueNext (u v : ℕ) (hu : u ∈ fiber q a m x) (hv : v ∈ fiber q a m x)
      (hne : u ≠ v) : (fib (a+6*u+1):ZMod q) ≠ (fib (a+6*v+1):ZMod q) := by
    simp only [fiber, Finset.mem_filter, Finset.mem_range] at hu hv
    intro hnext
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact distinct_six_states hl hsix rank a u v huv (by omega) ⟨hu.2.trans hv.2.symm,hnext⟩
    · exact distinct_six_states hl hsix rank a v u hvu (by omega) ⟨hv.2.trans hu.2.symm,hnext.symm⟩
  have nij := uniqueNext i j hi hj hij
  have nik := uniqueNext i k hi hk hik
  have njk := uniqueNext j k hj hk hjk
  simp only [fiber, Finset.mem_filter, Finset.mem_range] at hi hj hk
  have ci := cassini_along_six (ZMod q) a i
  have cj := cassini_along_six (ZMod q) a j
  have ck := cassini_along_six (ZMod q) a k
  rw [hi.2] at ci
  rw [hj.2] at cj
  rw [hk.2] at ck
  rcases three_next ci cj ck with h | h | h
  · exact nij h
  · exact nik h
  · exact njk h

theorem avoid_finite_two_point_fibers (primes : Finset ℕ) (bad : ℕ → Finset ℕ) (m : ℕ)
    (hs : ∀ q ∈ primes, (bad q).card ≤ 2) (hm : 2 * primes.card < m) :
    ∃ j < m, ∀ q ∈ primes, j ∉ bad q := by
  classical
  by_contra hn
  have hsub : Finset.range m ⊆ primes.biUnion bad := by
    intro j hj
    by_contra hmem
    apply hn
    refine ⟨j, Finset.mem_range.mp hj, ?_⟩
    intro q hq hjq
    exact hmem (Finset.mem_biUnion.mpr ⟨q,hq,hjq⟩)
  have hu : (primes.biUnion bad).card ≤ ∑ q ∈ primes, (bad q).card :=
    Finset.card_biUnion_le
  have hsum : (∑ q ∈ primes, (bad q).card) ≤ ∑ _q ∈ primes, 2 :=
    Finset.sum_le_sum hs
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_range] at hcard
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  omega

/-- A single ordinary index simultaneously avoids a prescribed residue for every
prime under the rank and block-size hypotheses, with any fixed squared index. -/
theorem simultaneous_avoidance {l : ℕ}
    (hl : l.Prime) (hsix : 6 < l) (primes : Finset ℕ)
    (hp : ∀ q ∈ primes, q.Prime) (rank : ∀ q ∈ primes, ∀ d, q ∣ fib d → l ∣ d)
    (a t r m : ℕ) (hml : m ≤ l) (hm : 2 * primes.card < m) :
    ∃ j < m, ∀ q ∈ primes, (fib (a+6*j):ZMod q) + (fib t:ZMod q)^2 ≠ (r:ZMod q) := by
  classical
  let bad (q : ℕ) := fiber q a m ((r:ZMod q) - (fib t:ZMod q)^2)
  have hb (q : ℕ) (hq : q ∈ primes) : (bad q).card ≤ 2 := by
    letI : Fact q.Prime := ⟨hp q hq⟩
    exact fiber_card_le_two hl hsix (rank q hq) a m hml _
  obtain ⟨j,hj,avoid⟩ := avoid_finite_two_point_fibers primes bad m hb hm
  refine ⟨j,hj,?_⟩
  intro q hq heq
  apply avoid q hq
  simp only [bad, fiber, Finset.mem_filter, Finset.mem_range]
  exact ⟨hj, eq_sub_iff_add_eq.mpr heq⟩

#print axioms fiber_card_le_two
#print axioms avoid_finite_two_point_fibers
#print axioms simultaneous_avoidance

end A154258.ModularGap.Arithmetic
