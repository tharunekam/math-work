module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

public section

namespace A154258.Lifting

variable {R : Type*} [CommRing R]

private abbrev f (n : ℕ) : R := (Nat.fib n : R)

private theorem rec (n : ℕ) : f (R := R) (n+2) = f n + f (n+1) := by
  unfold f
  rw [Nat.fib_add_two, Nat.cast_add]

private theorem addition (a d : ℕ) :
    f (R := R) (a + (d + 1)) = f a * f d + f (a+1) * f (d+1) := by
  simpa [f, Nat.add_assoc] using congrArg (fun n : ℕ => (n : R)) (Nat.fib_add a d)

private theorem wronskian (a d : ℕ) :
    f (R := R) a * f (a+d+1) - f (a+1) * f (a+d) = (-1 : R)^(a+1) * f d := by
  induction a with
  | zero => simp [f]
  | succ a ih =>
    rw [show a+1+d+1 = (a+d)+2 by omega, show a+1+d = a+d+1 by omega,
      rec, rec, pow_succ]
    linear_combination -ih

/-- Catalan's identity over any commutative ring for a nonnegative starting index. -/
theorem catalan (a L : ℕ) :
    (Nat.fib a : R) * (Nat.fib (a+2*L) : R) - (Nat.fib (a+L) : R)^2 =
      (-1 : R)^(a+1) * (Nat.fib L : R)^2 := by
  change f a * f (a+2*L) - (f (a+L))^2 = (-1 : R)^(a+1) * (f L)^2
  cases L with
  | zero => simp [f]; ring
  | succ d =>
    have h0 := addition (R := R) a d
    have h1 := addition (R := R) (a+(d+1)) d
    have hw := wronskian (R := R) a (d+1)
    rw [show a + 2*(d+1) = (a+(d+1))+(d+1) by omega, h1]
    linear_combination (f (a+(d+1))) * (-h0) + f (d+1) * hw

/-- Three equally spaced Fibonacci values cannot all lie in one residue class
if the prime modulus does not divide the Fibonacci number at the stride. -/
theorem three_way_escape [IsDomain R] (a L : ℕ) (bad : R)
    (h : (Nat.fib L : R) ≠ 0) :
    (Nat.fib a : R) ≠ bad ∨ (Nat.fib (a+L) : R) ≠ bad ∨
      (Nat.fib (a+2*L) : R) ≠ bad := by
  by_contra! hc
  obtain ⟨h0,h1,h2⟩ := hc
  have e := catalan (R := R) a L
  rw [h0,h1,h2, ← pow_two, sub_self] at e
  exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ h)) e.symm

/-- Reinsert one omitted prime into a modular avoidance problem.
`Good` can require the index parity and all earlier prime tests. -/
theorem lift_preserving [IsDomain R] (Good : ℕ → Prop) (a L : ℕ) (bad : R)
    (ha : Good a) (hperiod : ∀ j, Good j → Good (j+L))
    (hL : (Nat.fib L : R) ≠ 0) :
    ∃ j, a ≤ j ∧ j ≤ a+2*L ∧ Good j ∧ (Nat.fib j : R) ≠ bad := by
  rcases three_way_escape a L bad hL with h | h | h
  · exact ⟨a, le_rfl, by omega, ha, h⟩
  · exact ⟨a+L, by omega, by omega, hperiod a ha, h⟩
  · refine ⟨a+2*L, by omega, le_rfl, ?_, h⟩
    simpa [two_mul, Nat.add_assoc] using hperiod (a+L) (hperiod a ha)

/-- At fixed index parity a repeated Fibonacci value has at most two possible
successors. An orbit of distinct Fibonacci states therefore hits one forbidden
coordinate at most twice. -/
theorem successor_alternatives [IsDomain R] (a b : ℕ)
    (hpar : a % 2 = b % 2) (he : (Nat.fib a : R) = (Nat.fib b : R)) :
    (Nat.fib (a+1) : R) = (Nat.fib (b+1) : R) ∨
      (Nat.fib (a+1) : R) + (Nat.fib (b+1) : R) = (Nat.fib a : R) := by
  have hpow : (-1 : R)^(a+1) = (-1 : R)^(b+1) := by
    rw [neg_one_pow_eq_pow_mod_two (a+1), neg_one_pow_eq_pow_mod_two (b+1)]
    congr 1
    omega
  have hA := wronskian (R := R) a 1
  have hB := wronskian (R := R) b 1
  rw [rec] at hA hB
  change f (R := R) a = f b at he
  rw [← he, ← hpow] at hB
  have hprod : (f (R := R) (a+1) - f (b+1)) * (f (a+1) + f (b+1) - f a) = 0 := by
    linear_combination hB - hA
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

end A154258.Lifting

#print axioms A154258.Lifting.catalan
#print axioms A154258.Lifting.three_way_escape
#print axioms A154258.Lifting.lift_preserving
#print axioms A154258.Lifting.successor_alternatives

namespace A154258.Lifting

/-- A complete fixed-parity orbit with distinct states hits one first
coordinate at most twice, independently of the orbit length. -/
theorem fiber_card_le_two {R ι : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    (S : Finset ι) (s : ι → ℕ) (bad : R)
    (hpar : ∀ i ∈ S, ∀ j ∈ S, s i % 2 = s j % 2)
    (hinj : Set.InjOn (fun i => ((Nat.fib (s i) : R), (Nat.fib (s i+1) : R))) S) :
    (S.filter (fun i => (Nat.fib (s i) : R) = bad)).card ≤ 2 := by
  classical
  let A := S.filter (fun i => (Nat.fib (s i) : R) = bad)
  change A.card ≤ 2
  by_cases h : A.Nonempty
  · obtain ⟨j, hj⟩ := h
    have hj' := Finset.mem_filter.mp hj
    let succVal := fun i => (Nat.fib (s i+1) : R)
    let B : Finset R := {succVal j, bad - succVal j}
    have bound : A.card ≤ B.card := by
      apply Finset.card_le_card_of_injOn succVal
      · intro i hi
        have hi' := Finset.mem_filter.mp hi
        have hv := successor_alternatives (R := R) (s i) (s j)
          (hpar i hi'.1 j hj'.1) (hi'.2.trans hj'.2.symm)
        change succVal i ∈ ({succVal j, bad - succVal j} : Finset R)
        rcases hv with he | he
        · exact Finset.mem_insert.mpr (Or.inl he)
        · apply Finset.mem_insert_of_mem
          apply Finset.mem_singleton.mpr
          exact eq_sub_iff_add_eq.mpr (he.trans hi'.2)
      · intro i hi k hk hnext
        have hi' := Finset.mem_filter.mp hi
        have hk' := Finset.mem_filter.mp hk
        exact hinj hi'.1 hk'.1 (Prod.ext (hi'.2.trans hk'.2.symm) hnext)
    exact bound.trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

/-- An explicit union-bound lift: if the sum of the cardinalities of the
forbidden index sets is smaller than the candidate set, one index survives
all prime tests. Repetition in the forbidden sets is allowed. -/
theorem simultaneous_escape {ι κ : Type*} [DecidableEq ι]
    (I : Finset ι) (Q : Finset κ) (bad : κ → Finset ι)
    (h : ∑ q ∈ Q, (bad q).card < I.card) :
    ∃ i ∈ I, ∀ q ∈ Q, i ∉ bad q := by
  classical
  obtain ⟨i, hi, hmiss⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (Finset.card_biUnion_le.trans_lt h)
  exact ⟨i, hi, fun q hq hmem => hmiss (Finset.mem_biUnion.mpr ⟨q, hq, hmem⟩)⟩

end A154258.Lifting

#print axioms A154258.Lifting.fiber_card_le_two
#print axioms A154258.Lifting.simultaneous_escape

namespace A154258.Lifting

/-- A two-coordinate fixed-parity product orbit has at most twice the
second-coordinate cardinality in any forbidden sum fiber. This uses only
distinct first-coordinate Fibonacci states, not assumptions about the
second-coordinate values. -/
theorem pair_fiber_card_le_two_mul
    {R ι κ : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    (S : Finset ι) (T : Finset κ) (s : ι → ℕ) (v : κ → R) (bad : R)
    (hpar : ∀ i ∈ S, ∀ j ∈ S, s i % 2 = s j % 2)
    (hinj : Set.InjOn (fun i => ((Nat.fib (s i) : R), (Nat.fib (s i+1) : R))) S) :
    ((S.product T).filter (fun z => (Nat.fib (s z.1) : R) + v z.2 = bad)).card
      ≤ 2 * T.card := by
  classical
  let A := (S.product T).filter (fun z => (Nat.fib (s z.1) : R) + v z.2 = bad)
  let B : κ → Finset (ι × κ) := fun j =>
    (S.filter (fun i => (Nat.fib (s i) : R) = bad - v j)).image (fun i => (i,j))
  change A.card ≤ 2 * T.card
  have hsubset : A ⊆ T.biUnion B := by
    intro z hz
    have h := Finset.mem_filter.mp hz
    have hst := Finset.mem_product.mp h.1
    apply Finset.mem_biUnion.mpr
    refine ⟨z.2, hst.2, Finset.mem_image.mpr ⟨z.1, Finset.mem_filter.mpr ⟨hst.1, ?_⟩, ?_⟩⟩
    · exact eq_sub_iff_add_eq.mpr h.2
    · exact Prod.eta z
  calc
    A.card ≤ (T.biUnion B).card := Finset.card_le_card hsubset
    _ ≤ ∑ j ∈ T, (B j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ T, 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.card_image_le.trans (fiber_card_le_two S s (bad - v j) hpar hinj)
    _ = 2 * T.card := by simp [Nat.mul_comm]

end A154258.Lifting

#print axioms A154258.Lifting.pair_fiber_card_le_two_mul

namespace A154258.Lifting

/-- A return of the Fibonacci state to (0,1) has even length in any
commutative ring in which 1 and -1 are distinct. In particular, every
Pisano period modulo an odd prime is even. -/
theorem state_period_even {R : Type*} [CommRing R] (L : ℕ)
    (hchar : (1 : R) ≠ -1)
    (h0 : (Nat.fib L : R) = 0)
    (h1 : (Nat.fib (L+1) : R) = 1) : L % 2 = 0 := by
  change f (R := R) L = 0 at h0
  change f (R := R) (L+1) = 1 at h1
  have h := wronskian (R := R) L 1
  rw [h0, h1] at h
  have h' : (-1 : R)^(L+1) = -1 := by
    simpa [f] using h.symm
  rw [neg_one_pow_eq_pow_mod_two] at h'
  by_contra! hbad
  have he : (L+1) % 2 = 0 := by omega
  rw [he, pow_zero] at h'
  exact hchar h'

/-- Reflection of the Fibonacci state across a return to (0,1).
The second reflected index is b+1, so the predecessor b is nonnegative. -/
theorem reflection_at_period {R : Type*} [CommRing R] (a b : ℕ)
    (h0 : (Nat.fib (a+(b+1)) : R) = 0)
    (h1 : (Nat.fib (a+(b+1)+1) : R) = 1) :
    (Nat.fib a : R) = (-1 : R)^(a+1) * (Nat.fib (b+1) : R) ∧
    (Nat.fib (a+1) : R) = (-1 : R)^(a+2) * (Nat.fib b : R) := by
  change f (R := R) (a+(b+1)) = 0 at h0
  change f (R := R) (a+(b+1)+1) = 1 at h1
  have hA := wronskian (R := R) a (b+1)
  have hB := wronskian (R := R) (a+1) b
  rw [show a+1+b+1 = a+(b+1)+1 by omega,
    show a+1+b = a+(b+1) by omega] at hB
  rw [h0, h1, mul_one, mul_zero, sub_zero] at hA hB
  exact ⟨hA, hB⟩

/-- At odd index parity the reflected state has the same Fibonacci
value and complementary successor. This realizes the two alternatives
in successor_alternatives by a period reflection. -/
theorem odd_reflection_at_period {R : Type*} [CommRing R] (a b : ℕ)
    (ha : a % 2 = 1)
    (h0 : (Nat.fib (a+(b+1)) : R) = 0)
    (h1 : (Nat.fib (a+(b+1)+1) : R) = 1) :
    (Nat.fib a : R) = (Nat.fib (b+1) : R) ∧
    (Nat.fib (a+1) : R) + (Nat.fib (b+2) : R) = (Nat.fib (b+1) : R) := by
  obtain ⟨hA, hB⟩ := reflection_at_period a b h0 h1
  have e1 : (-1 : R)^(a+1) = 1 := by
    rw [neg_one_pow_eq_pow_mod_two, show (a+1)%2 = 0 by omega, pow_zero]
  have e2 : (-1 : R)^(a+2) = -1 := by
    rw [neg_one_pow_eq_pow_mod_two, show (a+2)%2 = 1 by omega, pow_one]
  rw [e1, one_mul] at hA
  rw [e2, neg_one_mul] at hB
  refine ⟨hA, ?_⟩
  change f (R := R) (a+1) + f (b+2) = f (b+1)
  change f (R := R) (a+1) = -f b at hB
  rw [rec]
  linear_combination hB

end A154258.Lifting

#print axioms A154258.Lifting.state_period_even
#print axioms A154258.Lifting.reflection_at_period
#print axioms A154258.Lifting.odd_reflection_at_period

namespace A154258.Lifting

/-- In an odd-index slice of a full state period, two equal Fibonacci values
can only occur at identical indices or at reflected indices. The assumption
on the state map is exactly the minimal-period distinctness property. -/
theorem odd_collision_only_reflection {R : Type*} [CommRing R] [IsDomain R]
    (T a b : ℕ) (ha : a < T) (hb : b < T)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1)
    (h0 : (Nat.fib T : R) = 0)
    (h1 : (Nat.fib (T+1) : R) = 1)
    (hinj : Set.InjOn (fun i : ℕ => ((Nat.fib i : R), (Nat.fib (i+1) : R))) (Set.Iio T))
    (he : (Nat.fib a : R) = (Nat.fib b : R)) :
    a = b ∨ a+b = T := by
  let c := T-a-1
  have hc : a+(c+1) = T := by dsimp [c]; omega
  have hc1 : a+(c+1)+1 = T+1 := by omega
  have hzero : (Nat.fib (a+(c+1)) : R) = 0 := by rw [hc]; exact h0
  have hone : (Nat.fib (a+(c+1)+1) : R) = 1 := by rw [hc1]; exact h1
  obtain ⟨hf, hs⟩ := odd_reflection_at_period a c haodd hzero hone
  rcases successor_alternatives (R := R) a b (haodd.trans hbodd.symm) he with h | h
  · exact Or.inl (hinj ha hb (Prod.ext he h))
  · have hcs : c+1 < T := by omega
    have hfb : (Nat.fib b : R) = (Nat.fib (c+1) : R) := he.symm.trans hf
    have hnext : (Nat.fib (b+1) : R) = (Nat.fib (c+2) : R) := by
      linear_combination h - hs + hf
    have hbc : b = c+1 := hinj hb hcs (Prod.ext hfb hnext)
    exact Or.inr (by omega)

/-- An odd-index coset which does not contain its reflected residue has
injective Fibonacci first coordinate, hence its forbidden-pair fiber bound
improves from twice the second-coordinate cardinality to that cardinality. -/
theorem odd_coset_collision_escape {R : Type*} [CommRing R] [IsDomain R]
    (T g a b : ℕ) (ha : a < T) (hb : b < T)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1)
    (h0 : (Nat.fib T : R) = 0)
    (h1 : (Nat.fib (T+1) : R) = 1)
    (hinj : Set.InjOn (fun i : ℕ => ((Nat.fib i : R), (Nat.fib (i+1) : R))) (Set.Iio T))
    (hcoset : a % g = b % g) (hno : (2*a)%g ≠ T%g)
    (he : (Nat.fib a : R) = (Nat.fib b : R)) :
    a = b := by
  rcases odd_collision_only_reflection T a b ha hb haodd hbodd h0 h1 hinj he with h | h
  · exact h
  · exfalso
    apply hno
    calc
      (2*a)%g = (a+a)%g := by rw [two_mul]
      _ = (a%g+a%g)%g := Nat.add_mod a a g
      _ = (a%g+b%g)%g := by rw [hcoset]
      _ = (a+b)%g := (Nat.add_mod a b g).symm
      _ = T%g := by rw [h]

end A154258.Lifting

#print axioms A154258.Lifting.odd_collision_only_reflection
#print axioms A154258.Lifting.odd_coset_collision_escape

namespace A154258.Lifting

/-- The first coordinate of the product of two Fibonacci states. -/
theorem state_add_first {R : Type*} [CommRing R] (a b : ℕ) :
    (Nat.fib (a+b) : R) =
      ((Nat.fib (a+1) : R) - (Nat.fib a : R)) * (Nat.fib b : R) +
        (Nat.fib a : R) * (Nat.fib (b+1) : R) := by
  change f (R := R) (a+b) = (f (a+1)-f a)*f b + f a*f (b+1)
  have h1 := addition (R := R) a b
  have h2 := addition (R := R) (a+1) b
  rw [show a+(b+1) = a+b+1 by omega] at h1
  rw [show a+1+(b+1) = a+b+2 by omega, rec (R := R) a] at h2
  have hr := rec (R := R) (a+b)
  linear_combination h2 - h1 - hr

/-- Complementary successors with equal first coordinates multiply to a
scalar state. For even a this is the negative initial state; for odd a
it is the positive initial state. -/
theorem complementary_state_sum {R : Type*} [CommRing R] (a b : ℕ)
    (he : (Nat.fib a : R) = (Nat.fib b : R))
    (hs : (Nat.fib (a+1) : R) + (Nat.fib (b+1) : R) = (Nat.fib a : R)) :
    (Nat.fib (a+b) : R) = 0 ∧
      (Nat.fib (a+b+1) : R) = (-1 : R)^(a+1) := by
  change f (R := R) a = f b at he
  change f (R := R) (a+1) + f (b+1) = f a at hs
  have h1 := state_add_first (R := R) a b
  change f (R := R) (a+b) = (f (a+1)-f a)*f b + f a*f (b+1) at h1
  have h2 := addition (R := R) a b
  rw [show a+(b+1) = a+b+1 by omega] at h2
  have hw := wronskian (R := R) a 1
  rw [rec] at hw
  simp only [f, Nat.fib_one, Nat.cast_one, mul_one] at hw
  change f (R := R) a * (f a + f (a+1)) - f (a+1)*f (a+1) = (-1 : R)^(a+1) at hw
  rw [← he] at h1 h2
  refine ⟨?_, ?_⟩
  · change f (R := R) (a+b) = 0
    linear_combination h1 + f a * hs
  · change f (R := R) (a+b+1) = (-1 : R)^(a+1)
    linear_combination h2 + hw + f (a+1) * hs

/-- Any return to the initial state is a period of both coordinates. -/
theorem state_period_shift {R : Type*} [CommRing R] (T a : ℕ)
    (h0 : (Nat.fib T : R) = 0)
    (h1 : (Nat.fib (T+1) : R) = 1) :
    (Nat.fib (a+T) : R) = (Nat.fib a : R) ∧
      (Nat.fib (a+T+1) : R) = (Nat.fib (a+1) : R) := by
  have h := state_add_first (R := R) a T
  have k := addition (R := R) a T
  change f (R := R) T = 0 at h0
  change f (R := R) (T+1) = 1 at h1
  change f (R := R) (a+T) = (f (a+1)-f a)*f T + f a*f (T+1) at h
  rw [show a+(T+1) = a+T+1 by omega] at k
  rw [h0,h1] at h k
  exact ⟨by simpa using h, by simpa using k⟩

/-- A collision of distinct even indices necessarily yields a negative
initial state at their sum. Thus if the negative state is absent from
the orbit, the whole even slice is injective. -/
theorem even_collision_negative_state {R : Type*} [CommRing R] [IsDomain R]
    (T a b : ℕ) (ha : a < T) (hb : b < T)
    (haeven : a % 2 = 0) (hbeven : b % 2 = 0)
    (hinj : Set.InjOn (fun i : ℕ => ((Nat.fib i : R), (Nat.fib (i+1) : R))) (Set.Iio T))
    (he : (Nat.fib a : R) = (Nat.fib b : R)) :
    a = b ∨ ((Nat.fib (a+b) : R) = 0 ∧ (Nat.fib (a+b+1) : R) = -1) := by
  rcases successor_alternatives (R := R) a b (haeven.trans hbeven.symm) he with h | h
  · exact Or.inl (hinj ha hb (Prod.ext he h))
  · obtain ⟨hz, hn⟩ := complementary_state_sum a b he h
    rw [neg_one_pow_eq_pow_mod_two, show (a+1)%2 = 1 by omega, pow_one] at hn
    exact Or.inr ⟨hz, hn⟩

end A154258.Lifting

#print axioms A154258.Lifting.state_add_first
#print axioms A154258.Lifting.complementary_state_sum
#print axioms A154258.Lifting.state_period_shift
#print axioms A154258.Lifting.even_collision_negative_state

namespace A154258.Lifting

/-- Reduce both Fibonacci coordinates modulo any positive state period. -/
theorem state_period_mod {R : Type*} [CommRing R] (T a : ℕ)
    (h0 : (Nat.fib T : R) = 0)
    (h1 : (Nat.fib (T+1) : R) = 1) :
    (Nat.fib (a%T) : R) = (Nat.fib a : R) ∧
      (Nat.fib (a%T+1) : R) = (Nat.fib (a+1) : R) := by
  have aux : ∀ k : ℕ,
      (Nat.fib (a%T+k*T) : R) = (Nat.fib (a%T) : R) ∧
      (Nat.fib (a%T+k*T+1) : R) = (Nat.fib (a%T+1) : R) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a%T+(k+1)*T = (a%T+k*T)+T by rw [Nat.add_mul, one_mul]; omega]
      obtain ⟨e1,e2⟩ := state_period_shift T (a%T+k*T) h0 h1
      exact ⟨e1.trans ih.1, e2.trans ih.2⟩
  have h := aux (a/T)
  rw [Nat.mul_comm (a/T) T, Nat.mod_add_div] at h
  exact ⟨h.1.symm,h.2.symm⟩

/-- In a minimal period the negative initial state, if present, lies
precisely at its halfway index. -/
theorem negative_state_is_half {R : Type*} [CommRing R] (T c : ℕ)
    (hc : c < T) (hchar : (1 : R) ≠ -1)
    (h0 : (Nat.fib T : R) = 0) (h1 : (Nat.fib (T+1) : R) = 1)
    (hinj : Set.InjOn (fun i : ℕ => ((Nat.fib i : R), (Nat.fib (i+1) : R))) (Set.Iio T))
    (hz : (Nat.fib c : R) = 0) (hn : (Nat.fib (c+1) : R) = -1) :
    c+c = T := by
  have hT : 0 < T := by omega
  have hc0 : c ≠ 0 := by
    intro he
    subst c
    apply hchar
    simpa using hn
  have e0 := state_add_first (R := R) c c
  have e1 := addition (R := R) c c
  change f (R := R) c = 0 at hz
  change f (R := R) (c+1) = -1 at hn
  change f (R := R) (c+c) = (f (c+1)-f c)*f c + f c*f (c+1) at e0
  rw [show c+(c+1) = c+c+1 by omega] at e1
  rw [hz,hn] at e0 e1
  have z : (Nat.fib (c+c) : R) = 0 := by simpa using e0
  have o : (Nat.fib (c+c+1) : R) = 1 := by simpa using e1
  obtain ⟨m0,m1⟩ := state_period_mod T (c+c) h0 h1
  have hm : (c+c)%T = 0 := by
    apply hinj (Nat.mod_lt _ hT) hT
    exact Prod.ext (by simpa using m0.trans z) (by simpa using m1.trans o)
  by_cases ht : c+c < T
  · rw [Nat.mod_eq_of_lt ht] at hm
    omega
  · have hs : c+c-T < T := by omega
    rw [Nat.mod_eq_sub_mod (by omega : T ≤ c+c), Nat.mod_eq_of_lt hs] at hm
    omega

/-- Exact necessary reflection condition for a distinct even-index
collision, including the exceptional absence of half-negation. -/
theorem even_collision_only_half_reflection {R : Type*} [CommRing R] [IsDomain R]
    (T a b : ℕ) (ha : a < T) (hb : b < T)
    (haeven : a % 2 = 0) (hbeven : b % 2 = 0)
    (hchar : (1 : R) ≠ -1)
    (h0 : (Nat.fib T : R) = 0) (h1 : (Nat.fib (T+1) : R) = 1)
    (hinj : Set.InjOn (fun i : ℕ => ((Nat.fib i : R), (Nat.fib (i+1) : R))) (Set.Iio T))
    (he : (Nat.fib a : R) = (Nat.fib b : R)) :
    a = b ∨ ((a+b)%T = T/2 ∧
      (Nat.fib (T/2) : R) = 0 ∧ (Nat.fib (T/2+1) : R) = -1) := by
  rcases even_collision_negative_state T a b ha hb haeven hbeven hinj he with h | ⟨hz,hn⟩
  · exact Or.inl h
  · have hT : 0 < T := by omega
    obtain ⟨m0,m1⟩ := state_period_mod T (a+b) h0 h1
    have z := m0.trans hz
    have n := m1.trans hn
    have hc := negative_state_is_half T ((a+b)%T) (Nat.mod_lt _ hT) hchar h0 h1 hinj z n
    have hidx : (a+b)%T = T/2 := by omega
    exact Or.inr ⟨hidx, by simpa only [hidx] using z, by simpa only [hidx] using n⟩

end A154258.Lifting

#print axioms A154258.Lifting.state_period_mod
#print axioms A154258.Lifting.negative_state_is_half
#print axioms A154258.Lifting.even_collision_only_half_reflection

namespace A154258.Lifting

/-- Cassini also controls collisions of a Fibonacci coordinate with the
negative of another coordinate at the same index parity. -/
theorem negative_successor_alternatives {R : Type*} [CommRing R] [IsDomain R]
    (a b : ℕ) (hpar : a % 2 = b % 2)
    (he : (Nat.fib a : R) = -(Nat.fib b : R)) :
    (Nat.fib (a+1) : R) = -(Nat.fib (b+1) : R) ∨
      (Nat.fib (a+1) : R) - (Nat.fib (b+1) : R) = (Nat.fib a : R) := by
  have hpow : (-1 : R)^(a+1) = (-1 : R)^(b+1) := by
    rw [neg_one_pow_eq_pow_mod_two (a+1), neg_one_pow_eq_pow_mod_two (b+1)]
    congr 1
    omega
  have hA := wronskian (R := R) a 1
  have hB := wronskian (R := R) b 1
  rw [rec] at hA hB
  change f (R := R) a = -f b at he
  have he' : f (R := R) b = -f a := by linear_combination he
  rw [he', ← hpow] at hB
  have hp : (f (R := R) (a+1) + f (b+1)) *
      (f (a+1) - f (b+1) - f a) = 0 := by
    linear_combination hB - hA
  rcases mul_eq_zero.mp hp with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- A signed complementary collision produces a scalar state at the
sum of the indices, with the opposite sign from an ordinary collision. -/
theorem negative_complementary_state_sum {R : Type*} [CommRing R] (a b : ℕ)
    (he : (Nat.fib a : R) = -(Nat.fib b : R))
    (hs : (Nat.fib (a+1) : R) - (Nat.fib (b+1) : R) = (Nat.fib a : R)) :
    (Nat.fib (a+b) : R) = 0 ∧
      (Nat.fib (a+b+1) : R) = -((-1 : R)^(a+1)) := by
  change f (R := R) a = -f b at he
  change f (R := R) (a+1) - f (b+1) = f a at hs
  have he' : f (R := R) b = -f a := by linear_combination he
  have h1 := state_add_first (R := R) a b
  change f (R := R) (a+b) = (f (a+1)-f a)*f b + f a*f (b+1) at h1
  have h2 := addition (R := R) a b
  rw [show a+(b+1) = a+b+1 by omega] at h2
  have hw := wronskian (R := R) a 1
  rw [rec] at hw
  simp only [f, Nat.fib_one, Nat.cast_one, mul_one] at hw
  change f (R := R) a * (f a + f (a+1)) - f (a+1)*f (a+1) = (-1 : R)^(a+1) at hw
  rw [he'] at h1 h2
  refine ⟨?_, ?_⟩
  · change f (R := R) (a+b) = 0
    linear_combination h1 - f a * hs
  · change f (R := R) (a+b+1) = -((-1 : R)^(a+1))
    linear_combination h2 - hw - f (a+1) * hs

/-- Two opposite full states imply the negative initial state at their
nonnegative index difference. This avoids constructing an inverse matrix. -/
theorem negative_state_difference {R : Type*} [CommRing R] [IsDomain R]
    (a d : ℕ) (hx : (Nat.fib (a+d) : R) = -(Nat.fib a : R))
    (hy : (Nat.fib (a+d+1) : R) = -(Nat.fib (a+1) : R)) :
    (Nat.fib d : R) = 0 ∧ (Nat.fib (d+1) : R) = -1 := by
  change f (R := R) (a+d) = -f a at hx
  change f (R := R) (a+d+1) = -f (a+1) at hy
  have hw := wronskian (R := R) a d
  rw [hx,hy] at hw
  have hn : (-1 : R)^(a+1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hz : f (R := R) d = 0 := by
    have hp : (-1 : R)^(a+1)*f d = 0 := by linear_combination -hw
    exact (mul_eq_zero.mp hp).resolve_left hn
  have e0 := state_add_first (R := R) a d
  change f (R := R) (a+d) = (f (a+1)-f a)*f d + f a*f (d+1) at e0
  have e1 := addition (R := R) a d
  rw [show a+(d+1) = a+d+1 by omega] at e1
  rw [hz,hx] at e0
  rw [hz,hy] at e1
  have hA : f (R := R) a * (f (d+1)+1) = 0 := by linear_combination -e0
  have hB : f (R := R) (a+1) * (f (d+1)+1) = 0 := by linear_combination -e1
  have hnon : f (R := R) a ≠ 0 ∨ f (R := R) (a+1) ≠ 0 := by
    by_contra! h
    have w := wronskian (R := R) a 1
    rw [h.1,h.2] at w
    exact hn (by simpa [f] using w.symm)
  refine ⟨hz, ?_⟩
  change f (R := R) (d+1) = -1
  rcases hnon with h | h
  · have e := (mul_eq_zero.mp hA).resolve_left h
    linear_combination e
  · have e := (mul_eq_zero.mp hB).resolve_left h
    linear_combination e

end A154258.Lifting

#print axioms A154258.Lifting.negative_successor_alternatives
#print axioms A154258.Lifting.negative_complementary_state_sum
#print axioms A154258.Lifting.negative_state_difference

namespace A154258.Lifting

/-- The residue of any positive-state return is zero in a minimal period. -/
theorem positive_state_mod_zero {R : Type*} [CommRing R] (T c : ℕ)
    (hT : 0 < T)
    (h0 : (Nat.fib T : R) = 0) (h1 : (Nat.fib (T+1) : R) = 1)
    (hinj : Set.InjOn (fun i : ℕ => ((Nat.fib i : R), (Nat.fib (i+1) : R))) (Set.Iio T))
    (hz : (Nat.fib c : R) = 0) (ho : (Nat.fib (c+1) : R) = 1) :
    c%T = 0 := by
  obtain ⟨m0,m1⟩ := state_period_mod T c h0 h1
  apply hinj (Nat.mod_lt _ hT) hT
  exact Prod.ext (by simpa using m0.trans hz) (by simpa using m1.trans ho)

/-- The residue of any negative-state return is exactly the half-period. -/
theorem negative_state_mod_half {R : Type*} [CommRing R] (T c : ℕ)
    (hT : 0 < T) (hchar : (1 : R) ≠ -1)
    (h0 : (Nat.fib T : R) = 0) (h1 : (Nat.fib (T+1) : R) = 1)
    (hinj : Set.InjOn (fun i : ℕ => ((Nat.fib i : R), (Nat.fib (i+1) : R))) (Set.Iio T))
    (hz : (Nat.fib c : R) = 0) (hn : (Nat.fib (c+1) : R) = -1) :
    c%T = T/2 ∧ (Nat.fib (T/2) : R) = 0 ∧ (Nat.fib (T/2+1) : R) = -1 := by
  obtain ⟨m0,m1⟩ := state_period_mod T c h0 h1
  have z := m0.trans hz
  have n := m1.trans hn
  have hc := negative_state_is_half T (c%T) (Nat.mod_lt _ hT) hchar h0 h1 hinj z n
  have hi : c%T = T/2 := by omega
  exact ⟨hi, by simpa only [hi] using z, by simpa only [hi] using n⟩

/-- Opposite full states at increasing indices force their difference to
be exactly the half-period, with a negative initial state there. -/
theorem negative_full_state_half_shift {R : Type*} [CommRing R] [IsDomain R]
    (T a b : ℕ) (hle : a ≤ b) (hb : b < T)
    (hchar : (1 : R) ≠ -1)
    (h0 : (Nat.fib T : R) = 0) (h1 : (Nat.fib (T+1) : R) = 1)
    (hinj : Set.InjOn (fun i : ℕ => ((Nat.fib i : R), (Nat.fib (i+1) : R))) (Set.Iio T))
    (hx : (Nat.fib a : R) = -(Nat.fib b : R))
    (hy : (Nat.fib (a+1) : R) = -(Nat.fib (b+1) : R)) :
    a+T/2 = b ∧ (Nat.fib (T/2) : R) = 0 ∧ (Nat.fib (T/2+1) : R) = -1 := by
  let d := b-a
  have hd : a+d = b := by dsimp [d]; omega
  have e0 : (Nat.fib (a+d) : R) = -(Nat.fib a : R) := by
    rw [hd]
    linear_combination hx
  have e1 : (Nat.fib (a+d+1) : R) = -(Nat.fib (a+1) : R) := by
    rw [hd]
    linear_combination hy
  obtain ⟨z,n⟩ := negative_state_difference a d e0 e1
  have hlt : d < T := by dsimp [d]; omega
  have hc := negative_state_is_half T d hlt hchar h0 h1 hinj z n
  have hi : d = T/2 := by omega
  exact ⟨by omega, by simpa only [hi] using z, by simpa only [hi] using n⟩

/-- Exact necessary dihedral condition for a fixed-parity square-coordinate
collision. Only reflection and (when present) negative half-translation
can generate a collision. -/
theorem square_collision_only_dihedral {R : Type*} [CommRing R] [IsDomain R]
    (T a b : ℕ) (ha : a < T) (hb : b < T)
    (hpar : a % 2 = b % 2) (hchar : (1 : R) ≠ -1)
    (h0 : (Nat.fib T : R) = 0) (h1 : (Nat.fib (T+1) : R) = 1)
    (hinj : Set.InjOn (fun i : ℕ => ((Nat.fib i : R), (Nat.fib (i+1) : R))) (Set.Iio T))
    (he : (Nat.fib a : R)^2 = (Nat.fib b : R)^2) :
    a = b ∨ (a+b)%T = 0 ∨
      ((a+T/2 = b ∨ b+T/2 = a ∨ (a+b)%T = T/2) ∧
        (Nat.fib (T/2) : R) = 0 ∧ (Nat.fib (T/2+1) : R) = -1) := by
  have hT : 0 < T := by omega
  have hp : ((Nat.fib a : R)-(Nat.fib b : R)) *
      ((Nat.fib a : R)+(Nat.fib b : R)) = 0 := by linear_combination he
  rcases mul_eq_zero.mp hp with h | h
  · have e := sub_eq_zero.mp h
    by_cases ho : a%2 = 1
    · rcases odd_collision_only_reflection T a b ha hb ho (hpar.symm.trans ho) h0 h1 hinj e with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by rw [h]; simp))
    · have haeven : a%2 = 0 := by omega
      rcases even_collision_only_half_reflection T a b ha hb haeven (hpar.symm.trans haeven)
        hchar h0 h1 hinj e with h | ⟨hi,z,n⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨Or.inr (Or.inr hi),z,n⟩)
  · have e : (Nat.fib a : R) = -(Nat.fib b : R) := by linear_combination h
    rcases negative_successor_alternatives a b hpar e with hs | hs
    · by_cases hl : a ≤ b
      · obtain ⟨hi,z,n⟩ := negative_full_state_half_shift T a b hl hb hchar h0 h1 hinj e hs
        exact Or.inr (Or.inr ⟨Or.inl hi,z,n⟩)
      · have e' : (Nat.fib b : R) = -(Nat.fib a : R) := by linear_combination e
        have hs' : (Nat.fib (b+1) : R) = -(Nat.fib (a+1) : R) := by linear_combination hs
        obtain ⟨hi,z,n⟩ := negative_full_state_half_shift T b a (by omega) ha hchar h0 h1 hinj e' hs'
        exact Or.inr (Or.inr ⟨Or.inr (Or.inl hi),z,n⟩)
    · obtain ⟨z,n⟩ := negative_complementary_state_sum a b e hs
      by_cases ho : a%2 = 1
      · rw [neg_one_pow_eq_pow_mod_two, show (a+1)%2 = 0 by omega, pow_zero] at n
        obtain ⟨hi,z',n'⟩ := negative_state_mod_half T (a+b) hT hchar h0 h1 hinj z n
        exact Or.inr (Or.inr ⟨Or.inr (Or.inr hi),z',n'⟩)
      · rw [neg_one_pow_eq_pow_mod_two, show (a+1)%2 = 1 by omega, pow_one, neg_neg] at n
        exact Or.inr (Or.inl (positive_state_mod_zero T (a+b) hT h0 h1 hinj z n))

end A154258.Lifting

#print axioms A154258.Lifting.positive_state_mod_zero
#print axioms A154258.Lifting.negative_state_mod_half
#print axioms A154258.Lifting.negative_full_state_half_shift
#print axioms A154258.Lifting.square_collision_only_dihedral

namespace A154258.Lifting

/-- Any scalar state with successor square one at the sum of two indices
implies equality of their squared Fibonacci coordinates. -/
theorem square_eq_of_scalar_sum {R : Type*} [CommRing R] (a b : ℕ)
    (hz : (Nat.fib (a+b) : R) = 0)
    (hs : (Nat.fib (a+b+1) : R)^2 = 1) :
    (Nat.fib a : R)^2 = (Nat.fib b : R)^2 := by
  change f (R := R) (a+b) = 0 at hz
  change (f (R := R) (a+b+1))^2 = 1 at hs
  have h := wronskian (R := R) a b
  rw [hz, mul_zero, sub_zero] at h
  have hn : ((-1 : R)^(a+1))^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm (a+1) 2, pow_mul]
    simp
  have e := congrArg (fun x : R => x^2) h
  rw [mul_pow, mul_pow, hs, hn, mul_one, one_mul] at e
  exact e

/-- The reflection and negative-half-translation conditions also suffice
for a squared-coordinate collision. Together with the necessity theorem,
this is the exact fixed-parity dihedral classification. -/
theorem square_collision_of_dihedral {R : Type*} [CommRing R]
    (T a b : ℕ)
    (h0 : (Nat.fib T : R) = 0) (h1 : (Nat.fib (T+1) : R) = 1)
    (hc : a = b ∨ (a+b)%T = 0 ∨
      ((a+T/2 = b ∨ b+T/2 = a ∨ (a+b)%T = T/2) ∧
        (Nat.fib (T/2) : R) = 0 ∧ (Nat.fib (T/2+1) : R) = -1)) :
    (Nat.fib a : R)^2 = (Nat.fib b : R)^2 := by
  rcases hc with h | h | ⟨h,z,n⟩
  · rw [h]
  · obtain ⟨m0,m1⟩ := state_period_mod T (a+b) h0 h1
    rw [h] at m0 m1
    have e0 : (Nat.fib (a+b) : R) = 0 := by simpa using m0.symm
    have e1 : (Nat.fib (a+b+1) : R) = 1 := by simpa using m1.symm
    exact square_eq_of_scalar_sum a b e0 (by rw [e1]; simp)
  · rcases h with h | h | h
    · have e : (Nat.fib b : R) = -(Nat.fib a : R) := by
        simpa [z,n,h] using state_add_first (R := R) a (T/2)
      rw [e, neg_sq]
    · have e : (Nat.fib a : R) = -(Nat.fib b : R) := by
        simpa [z,n,h] using state_add_first (R := R) b (T/2)
      rw [e, neg_sq]
    · obtain ⟨m0,m1⟩ := state_period_mod T (a+b) h0 h1
      rw [h,z] at m0
      rw [h,n] at m1
      exact square_eq_of_scalar_sum a b m0.symm (by rw [← m1]; simp)

/-- Full necessary-and-sufficient squared-coordinate collision criterion. -/
theorem square_collision_dihedral_iff {R : Type*} [CommRing R] [IsDomain R]
    (T a b : ℕ) (ha : a < T) (hb : b < T)
    (hpar : a % 2 = b % 2) (hchar : (1 : R) ≠ -1)
    (h0 : (Nat.fib T : R) = 0) (h1 : (Nat.fib (T+1) : R) = 1)
    (hinj : Set.InjOn (fun i : ℕ => ((Nat.fib i : R), (Nat.fib (i+1) : R))) (Set.Iio T)) :
    ((Nat.fib a : R)^2 = (Nat.fib b : R)^2) ↔
      (a = b ∨ (a+b)%T = 0 ∨
        ((a+T/2 = b ∨ b+T/2 = a ∨ (a+b)%T = T/2) ∧
          (Nat.fib (T/2) : R) = 0 ∧ (Nat.fib (T/2+1) : R) = -1)) := by
  exact ⟨square_collision_only_dihedral T a b ha hb hpar hchar h0 h1 hinj,
    square_collision_of_dihedral T a b h0 h1⟩

end A154258.Lifting

#print axioms A154258.Lifting.square_eq_of_scalar_sum
#print axioms A154258.Lifting.square_collision_of_dihedral
#print axioms A154258.Lifting.square_collision_dihedral_iff

namespace A154258.Lifting

/-- Generic two-coordinate fiber bound by slicing in the first coordinate. -/
theorem pair_fiber_card_le_slice_left {R ι κ : Type*}
    [AddGroup R] [DecidableEq R]
    (S : Finset ι) (T : Finset κ) (u : ι → R) (v : κ → R) (bad : R) (m : ℕ)
    (hm : ∀ z : R, (S.filter (fun i => u i = z)).card ≤ m) :
    ((S.product T).filter (fun z => u z.1 + v z.2 = bad)).card ≤ m*T.card := by
  classical
  let A := (S.product T).filter (fun z => u z.1 + v z.2 = bad)
  let B : κ → Finset (ι × κ) := fun j =>
    (S.filter (fun i => u i = bad - v j)).image (fun i => (i,j))
  change A.card ≤ m*T.card
  have hsubset : A ⊆ T.biUnion B := by
    intro z hz
    have h := Finset.mem_filter.mp hz
    have hst := Finset.mem_product.mp h.1
    apply Finset.mem_biUnion.mpr
    refine ⟨z.2, hst.2, Finset.mem_image.mpr ⟨z.1, Finset.mem_filter.mpr ⟨hst.1, ?_⟩, Prod.eta z⟩⟩
    exact eq_sub_iff_add_eq.mpr h.2
  calc
    A.card ≤ (T.biUnion B).card := Finset.card_le_card hsubset
    _ ≤ ∑ j ∈ T, (B j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ T, m := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.card_image_le.trans (hm (bad-v j))
    _ = m*T.card := by simp [Nat.mul_comm]

/-- Symmetric slicing in the second coordinate, for a commutative group. -/
theorem pair_fiber_card_le_slice_right {R ι κ : Type*}
    [AddCommGroup R] [DecidableEq R]
    (S : Finset ι) (T : Finset κ) (u : ι → R) (v : κ → R) (bad : R) (m : ℕ)
    (hm : ∀ z : R, (T.filter (fun j => v j = z)).card ≤ m) :
    ((S.product T).filter (fun z => u z.1 + v z.2 = bad)).card ≤ m*S.card := by
  classical
  let A := (S.product T).filter (fun z => u z.1 + v z.2 = bad)
  let B : ι → Finset (ι × κ) := fun i =>
    (T.filter (fun j => v j = bad - u i)).image (fun j => (i,j))
  change A.card ≤ m*S.card
  have hsubset : A ⊆ S.biUnion B := by
    intro z hz
    have h := Finset.mem_filter.mp hz
    have hst := Finset.mem_product.mp h.1
    apply Finset.mem_biUnion.mpr
    refine ⟨z.1, hst.1, Finset.mem_image.mpr ⟨z.2, Finset.mem_filter.mpr ⟨hst.2, ?_⟩, Prod.eta z⟩⟩
    exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h.2)
  calc
    A.card ≤ (S.biUnion B).card := Finset.card_le_card hsubset
    _ ≤ ∑ i ∈ S, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ S, m := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.card_image_le.trans (hm (bad-u i))
    _ = m*S.card := by simp [Nat.mul_comm]

/-- The exact symmetric bound used for two-coordinate coset lifting. -/
theorem pair_fiber_card_le_min_slices {R ι κ : Type*}
    [AddCommGroup R] [DecidableEq R]
    (S : Finset ι) (T : Finset κ) (u : ι → R) (v : κ → R) (bad : R) (m n : ℕ)
    (hm : ∀ z : R, (S.filter (fun i => u i = z)).card ≤ m)
    (hn : ∀ z : R, (T.filter (fun j => v j = z)).card ≤ n) :
    ((S.product T).filter (fun z => u z.1 + v z.2 = bad)).card ≤ min (m*T.card) (n*S.card) := by
  exact le_min (pair_fiber_card_le_slice_left S T u v bad m hm)
    (pair_fiber_card_le_slice_right S T u v bad n hn)

end A154258.Lifting

#print axioms A154258.Lifting.pair_fiber_card_le_slice_left
#print axioms A154258.Lifting.pair_fiber_card_le_slice_right
#print axioms A154258.Lifting.pair_fiber_card_le_min_slices

namespace A154258.Lifting

/-- The exact period test for the squared Fibonacci sequence: evaluating
at zero and one recovers a scalar state, and a scalar state whose square is
one propagates to every subsequent coordinate. -/
theorem square_period_iff_scalar {R : Type*} [CommRing R] [IsDomain R]
    (d : ℕ) :
    (∀ a : ℕ, (Nat.fib (a+d) : R)^2 = (Nat.fib a : R)^2) ↔
      ((Nat.fib d : R) = 0 ∧ (Nat.fib (d+1) : R)^2 = 1) := by
  constructor
  · intro h
    have hz := h 0
    have ho := h 1
    have hzero : (Nat.fib d : R)^2 = 0 := by simpa using hz
    have hone : (Nat.fib (d+1) : R)^2 = 1 := by
      simpa [Nat.add_comm] using ho
    exact ⟨(by exact (mul_eq_zero.mp (by simpa [pow_two] using hzero)).elim id id), hone⟩
  · rintro ⟨hz, hs⟩ a
    have h := state_add_first (R := R) a d
    rw [hz, mul_zero, zero_add] at h
    rw [h, mul_pow, hs, mul_one]

/-- A square-sequence period reduces modulo the minimal full-state period
to zero or to the unique negative half-state. This needs no fixed-parity
restriction on the index being squared. -/
theorem square_period_mod_classification {R : Type*} [CommRing R] [IsDomain R]
    (T d : ℕ) (hT : 0 < T) (hchar : (1 : R) ≠ -1)
    (h0 : (Nat.fib T : R) = 0) (h1 : (Nat.fib (T+1) : R) = 1)
    (hinj : Set.InjOn (fun i : ℕ => ((Nat.fib i : R), (Nat.fib (i+1) : R))) (Set.Iio T)) :
    (∀ a : ℕ, (Nat.fib (a+d) : R)^2 = (Nat.fib a : R)^2) ↔
      (d%T = 0 ∨ (d%T = T/2 ∧
        (Nat.fib (T/2) : R) = 0 ∧ (Nat.fib (T/2+1) : R) = -1)) := by
  rw [square_period_iff_scalar]
  constructor
  · rintro ⟨hz,hs⟩
    have hp : ((Nat.fib (d+1) : R)-1)*((Nat.fib (d+1) : R)+1) = 0 := by
      linear_combination hs
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl (positive_state_mod_zero T d hT h0 h1 hinj hz (sub_eq_zero.mp h))
    · have hn : (Nat.fib (d+1) : R) = -1 := by linear_combination h
      exact Or.inr (negative_state_mod_half T d hT hchar h0 h1 hinj hz hn)
  · intro h
    obtain ⟨m0,m1⟩ := state_period_mod T d h0 h1
    rcases h with he | ⟨he,hz,hn⟩
    · rw [he] at m0 m1
      have z : (Nat.fib d : R) = 0 := by simpa using m0.symm
      have o : (Nat.fib (d+1) : R) = 1 := by simpa using m1.symm
      exact ⟨z, by rw [o]; simp⟩
    · rw [he,hz] at m0
      rw [he,hn] at m1
      exact ⟨m0.symm, by rw [← m1]; simp⟩

end A154258.Lifting

#print axioms A154258.Lifting.square_period_iff_scalar
#print axioms A154258.Lifting.square_period_mod_classification
