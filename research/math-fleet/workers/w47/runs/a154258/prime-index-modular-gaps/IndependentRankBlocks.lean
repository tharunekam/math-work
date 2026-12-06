import ModularGapPrimeClasses
import ModularGapReduction
import Mathlib.Data.Nat.ChineseRemainder

set_option autoImplicit false

namespace A154258.ModularGap.RankBlocks

open Nat A154258.ModularGap.Arithmetic A154258.ModularGap.Reduction

theorem distinct_twelve_states {q l : ℕ}
    (hl : l.Prime) (hsix : 6 < l) (rank : ∀ d, q ∣ fib d → l ∣ d)
    (a i j : ℕ) (hlt : i < j) (hspan : j < i+l) :
    ¬((fib (a+12*i):ZMod q) = (fib (a+12*j):ZMod q) ∧
      (fib (a+12*i+1):ZMod q) = (fib (a+12*j+1):ZMod q)) := by
  intro ⟨h0,h1⟩
  let e := j-i
  have he : i+e=j := by dsimp [e]; omega
  have hepos : 0<e := by dsimp [e]; omega
  have helt : e<l := by dsimp [e]; omega
  have heq : a+12*i+12*e = a+12*j := by omega
  have hd := modulus_dvd_fib_difference (q:=q) (s:=a+12*i) (e:=12*e)
    (by simpa only [heq] using h0) (by simpa only [heq] using h1)
  rcases hl.dvd_mul.mp (rank _ hd) with h | h
  · have h' : l ∣ 3*4 := h
    rcases hl.dvd_mul.mp h' with h3 | h4
    · have := Nat.le_of_dvd (by decide : 0<3) h3
      omega
    · have := Nat.le_of_dvd (by decide : 0<4) h4
      omega
  · have := Nat.le_of_dvd hepos h
    omega

theorem cassini_along_twelve (R : Type*) [CommRing R] (a j : ℕ) :
    (fib (a+12*j+1):R)^2 - (fib (a+12*j):R)*(fib (a+12*j+1):R) -
      (fib (a+12*j):R)^2 = (-1:R)^a := by
  have ht : (-1:R)^12 = 1 := by ring
  rw [cassini, pow_add, pow_mul, ht, one_pow, mul_one]

noncomputable def twelveFiber (q a m : ℕ) (x : ZMod q) : Finset ℕ := by
  classical
  exact (Finset.range m).filter fun j => (fib (a + 12*j) : ZMod q) = x

/-- Each prime excludes at most two ordinary indices in one admissible block. -/
theorem twelve_fiber_card_le_two {q l : ℕ} [Fact q.Prime]
    (hl : l.Prime) (hsix : 6 < l) (rank : ∀ d, q ∣ fib d → l ∣ d)
    (a m : ℕ) (hml : m ≤ l) (x : ZMod q) : (twelveFiber q a m x).card ≤ 2 := by
  classical
  by_contra hlarge
  have hlt : 2 < (twelveFiber q a m x).card := by omega
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp hlt
  have uniqueNext (u v : ℕ) (hu : u ∈ twelveFiber q a m x) (hv : v ∈ twelveFiber q a m x)
      (hne : u ≠ v) : (fib (a+12*u+1):ZMod q) ≠ (fib (a+12*v+1):ZMod q) := by
    simp only [twelveFiber, Finset.mem_filter, Finset.mem_range] at hu hv
    intro hnext
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact distinct_twelve_states hl hsix rank a u v huv (by omega) ⟨hu.2.trans hv.2.symm,hnext⟩
    · exact distinct_twelve_states hl hsix rank a v u hvu (by omega) ⟨hv.2.trans hu.2.symm,hnext.symm⟩
  have nij := uniqueNext i j hi hj hij
  have nik := uniqueNext i k hi hk hik
  have njk := uniqueNext j k hj hk hjk
  simp only [twelveFiber, Finset.mem_filter, Finset.mem_range] at hi hj hk
  have ci := cassini_along_twelve (ZMod q) a i
  have cj := cassini_along_twelve (ZMod q) a j
  have ck := cassini_along_twelve (ZMod q) a k
  rw [hi.2] at ci
  rw [hj.2] at cj
  rw [hk.2] at ck
  rcases three_next ci cj ck with h | h | h
  · exact nij h
  · exact nik h
  · exact njk h

theorem twelve_avoidance {l : ℕ}
    (hl : l.Prime) (hsix : 6 < l) (primes : Finset ℕ)
    (hp : ∀ q ∈ primes, q.Prime) (rank : ∀ q ∈ primes, ∀ d, q ∣ fib d → l ∣ d)
    (a t r m : ℕ) (hml : m ≤ l) (hm : 2 * primes.card < m) :
    ∃ j < m, ∀ q ∈ primes, (fib (a+12*j):ZMod q) + (fib t:ZMod q)^2 ≠ (r:ZMod q) := by
  classical
  let bad (q : ℕ) := twelveFiber q a m ((r:ZMod q) - (fib t:ZMod q)^2)
  have hb (q : ℕ) (hq : q ∈ primes) : (bad q).card ≤ 2 := by
    let _ : Fact q.Prime := ⟨hp q hq⟩
    exact twelve_fiber_card_le_two hl hsix (rank q hq) a m hml _
  obtain ⟨j,hj,avoid⟩ := avoid_finite_two_point_fibers primes bad m hb hm
  refine ⟨j,hj,?_⟩
  intro q hq heq
  apply avoid q hq
  simp only [bad, twelveFiber, Finset.mem_filter, Finset.mem_range]
  exact ⟨hj, eq_sub_iff_add_eq.mpr heq⟩

/-- Values in a block factor through the index modulo the prime rank. -/
theorem periodic_value {b l : ℕ} (hz : b ∣ fib (2*l)) (a : ℕ) :
    ∀ j : ℕ, (fib (a+12*(j+l)):ZMod b)=(fib (a+12*j):ZMod b) := by
  let R := ZMod b
  have zero : (fib (2*l):R)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hz
  have sq : (fib (2*l+1):R)^2=1 := by
    rw [coefficient_square R (2*l) zero, pow_mul, show (-1:R)^2=1 by ring, one_pow]
  have four (n : ℕ) : (fib (4*l+n):R)=(fib n:R) := by
    rw [show 4*l+n=2*l+(2*l+n) by omega,translate_zero R (2*l) zero (2*l+n),
      translate_zero R (2*l) zero n,←mul_assoc,←pow_two,sq,one_mul]
  intro j
  change (fib (a+12*(j+l)):R)=(fib (a+12*j):R)
  rw [show a+12*(j+l)=4*l+(4*l+(4*l+(a+12*j))) by omega]
  rw [four, four, four]

theorem value_of_modEq {b l : ℕ} (hz : b ∣ fib (2*l)) (a : ℕ) {i j : ℕ}
    (h : i ≡ j [MOD l]) :
    (fib (a+12*i):ZMod b)=(fib (a+12*j):ZMod b) := by
  let value (u : ℕ) := (fib (a+12*u):ZMod b)
  have step (x k : ℕ) : value (x+l*k)=value x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (periodic_value hz a (x+l*k)).trans ih
  rcases le_total i j with hle | hle
  · obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add hle).mp h
    rw [hk]
    exact (step i k).symm
  · obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add hle).mp h.symm
    rw [hk]
    exact step j k

theorem independent_rank_blocks (L : Finset ℕ) (M a t r : ℕ) (hM : 0<M)
    (hp : ∀ l ∈ L, l.Prime ∧ 6<l)
    (hc : ∀ b ∈ M.primeFactors, ∃ l ∈ L, b ∣ fib (2*l)) :
    ∃ j < (∏ l ∈ L, l), ∀ threshold : ℕ, ∃ p > threshold, p.Prime ∧
      p+fib (a+12*j)+fib t^2 ≡ r [MOD M] := by
  classical
  let good (l j : ℕ) := ∀ b ∈ (fib (2*l)).primeFactors,
    (fib (a+12*j):ZMod b)+(fib t:ZMod b)^2 ≠ (r:ZMod b)
  have locals (l : ℕ) (hl : l ∈ L) : ∃ j, good l j := by
    obtain ⟨hlp,hbig⟩ := hp l hl
    let factors := (fib (2*l)).primeFactors
    have bound := double_prime_block_long_enough hlp hbig
    have rank (b : ℕ) (hb : b ∈ factors) (d : ℕ) (hd : b ∣ fib d) : l ∣ d := by
      obtain ⟨hbp,hbd,_⟩ := Nat.mem_primeFactors.mp hb
      exact double_prime_index_dvd_of_common_zero hbp hlp hbd hd
    obtain ⟨j,_,ok⟩ := twelve_avoidance hlp hbig factors
      (fun _ hb => (Nat.mem_primeFactors.mp hb).1) rank a t r l le_rfl (by
        dsimp [factors]
        omega)
    exact ⟨j,ok⟩
  let seed (l : ℕ) : ℕ := if hl : l ∈ L then Classical.choose (locals l hl) else 0
  have hseed (l : ℕ) (hl : l ∈ L) : good l (seed l) := by
    simpa only [seed,dif_pos hl] using Classical.choose_spec (locals l hl)
  have nz (l : ℕ) (hl : l ∈ L) : id l ≠ 0 := (hp l hl).1.ne_zero
  have cop : Set.Pairwise (↑L : Set ℕ) (fun l k : ℕ => (id l).Coprime (id k)) := by
    intro l hl k hk hne
    exact (Nat.coprime_primes (hp l hl).1 (hp k hk).1).mpr hne
  let root := Nat.chineseRemainderOfFinset seed id L nz cop
  have avoid (b : ℕ) (hb : b ∈ M.primeFactors) :
      ((fib (a+12*(root:ℕ))+fib t^2 : ℕ):ZMod b)≠(r:ZMod b) := by
    obtain ⟨l,hl,hd⟩ := hc b hb
    have hbp := (Nat.mem_primeFactors.mp hb).1
    have hpos : 0<fib (2*l) := Nat.fib_pos.mpr (by have := (hp l hl).2; omega)
    have hb' := hbp.mem_primeFactors hd hpos.ne'
    have hm : (root:ℕ) ≡ seed l [MOD l] := root.property l hl
    rw [Nat.cast_add,Nat.cast_pow,value_of_modEq hd a hm]
    exact hseed l hl b hb'
  refine ⟨root,?_,?_⟩
  · exact Nat.chineseRemainderOfFinset_lt_prod seed id nz cop
  · simpa only [Nat.add_assoc] using actual_primes_of_avoidance M r
      (fib (a+12*(root:ℕ))+fib t^2) hM avoid

#print axioms twelve_fiber_card_le_two
#print axioms periodic_value
#print axioms independent_rank_blocks

end A154258.ModularGap.RankBlocks
