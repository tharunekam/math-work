# R47 Lean API map

Pinned Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
Exact target:
`Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1`.

This is an API/provenance note, not a candidate proof. No R47 proof was authored
or compiled. The source manifest records 16 exact Mathlib files and two
selected-repository examples; every saved Git blob was recomputed from its bytes.
Signatures below specialize polymorphic declarations to naturals when that
makes their use clearer. The linked sources preserve full implicit binders.

## Recommended proof organization

Use `Finset.eraseInduction`, with the property generalized over numerator x
and threshold L (D can be fixed or also generalized). Identify the pivot,
prove the exact erase/update balance, and invoke the erased-support induction
hypothesis before establishing the original strict deficit.

The controller's simplification is valid: for y = x+x/q, exact divisibility
and x>0 give x/q>0, hence x<y. The induction result at iteration zero gives
y≤D: use its terminal equality if the erased support has cardinality zero,
and its strict-before clause otherwise. Therefore x<D without a separate
strict-product theorem. This reduces the essential order API.

## 1. Prime-factor membership and natural primality

Directly verified in
[PrimeFin.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/PrimeFin.lean):

```lean
Nat.mem_primeFactors :
  p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0

Nat.mem_primeFactors_of_ne_zero (hn : n ≠ 0) :
  p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n

Nat.Prime.mem_primeFactors (hp : p.Prime) (hdvd : p ∣ n) (hn : n ≠ 0) :
  p ∈ n.primeFactors

Nat.prime_of_mem_primeFactors (hp : p ∈ n.primeFactors) : p.Prime
Nat.dvd_of_mem_primeFactors (hp : p ∈ n.primeFactors) : p ∣ n
```

The first theorem is at line 41; the constructor-style lemma is at 47; the
two projections are at 64–65. In particular, building membership requires
the nonzero numerator, while extracting membership data needs no new
nonzero argument.

Directly verified in
[Nat/Prime/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Prime/Defs.lean):

```lean
Nat.prime_dvd_prime_iff_eq (hp : p.Prime) (hq : q.Prime) :
  p ∣ q ↔ p = q

Nat.Prime.coprime_iff_not_dvd (hp : p.Prime) :
  Nat.Coprime p n ↔ ¬ p ∣ n

Nat.Prime.dvd_mul (hp : p.Prime) :
  p ∣ m * n ↔ p ∣ m ∨ p ∣ n

Nat.prime_iff : p.Prime ↔ _root_.Prime p
```

The alias `Nat.Prime.prime` is the forward direction of the last equivalence.
Do not confuse the natural-number predicate `Nat.Prime` with the generic
monoid predicate `Prime`.

## 2. Prime divisibility through a finite product

The lowest-risk natural-number route uses the preceding prime/coprime
equivalence together with the exact finite-product equivalence in
[GCD/BigOperators.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/GCD/BigOperators.lean):

```lean
Nat.coprime_prod_right_iff :
  Nat.Coprime x (∏ i ∈ t, s i) ↔ ∀ i ∈ t, Nat.Coprime x (s i)

Nat.Coprime.prod_right :
  (∀ i ∈ t, Nat.Coprime x (s i)) →
    Nat.Coprime x (∏ i ∈ t, s i)
```

The first is at line 42; the second is its declared reverse-direction alias
at line 50. Thus, for prime x, nondivisibility of every factor implies
nondivisibility of the product. Contraposition gives the required prime-factor
existence argument. For proving a prime divisor of x belongs to S, one can
assume it is absent from S, prove it coprime to each prime in S, and contradict
its divisibility of the product. This avoids guessing a convenience theorem.

A directly verified alternate bridge is available:
[Group/Finset/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean)
has

```lean
Finset.prod_map_toList (s : Finset ι) (f : ι → M) :
  (s.toList.map f).prod = s.prod f

Finset.prod_toList (s : Finset M) :
  s.toList.prod = ∏ x ∈ s, x
```

and [List/Prime.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/List/Prime.lean) has the GLOBAL
generic-prime declarations

```lean
Prime.dvd_prod_iff (hp : Prime p) :
  p ∣ L.prod ↔ ∃ a ∈ L, p ∣ a

Prime.not_dvd_prod (hp : Prime p) (hL : ∀ a ∈ L, ¬ p ∣ a) :
  ¬ p ∣ L.prod

mem_list_primes_of_dvd_prod (hp : Prime p)
    (hL : ∀ q ∈ L, Prime q) (hpL : p ∣ L.prod) :
  p ∈ L
```

The last theorem additionally requires the generic cancellation/unit
typeclasses present for naturals. The file uses `open List`, not
`namespace List`: do not incorrectly prefix these three declarations with
`List.`.

**Unverified convenience name:** no declaration of
`Nat.Prime.dvd_finset_prod_iff` or `Prime.dvd_finset_prod` was located.
Do not use either guessed name. The coprime route above is fully source-verified
and avoids List-to-Finset membership bookkeeping.

For the odd-prime maximum argument, a particularly direct verified lemma is
in [Nat/Prime/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Prime/Basic.lean), line 222:

```lean
Nat.Prime.dvd_mul_of_dvd_ne (h_ne : p₁ ≠ p₂)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h₁ : p₁ ∣ n) (h₂ : p₂ ∣ n) :
  p₁ * p₂ ∣ n
```

Apply with p₁=2 and p₂=q to combine evenness of p+1 with hypothetical
q-divisibility. This supplies 2*q dividing p+1.

## 3. Maximum, filtered membership, and the pivot supremum

In [Finset/Max.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Max.lean), the section
variables s and H are explicit:

```lean
Finset.max'_mem (s : Finset ℕ) (H : s.Nonempty) :
  s.max' H ∈ s

Finset.le_max' (s : Finset ℕ) (x : ℕ) (H2 : x ∈ s) :
  x ≤ s.max' ⟨x, H2⟩

Finset.max'_le (s : Finset ℕ) (H : s.Nonempty) (x : ℕ)
    (H2 : ∀ y ∈ s, y ≤ x) :
  s.max' H ≤ x

Finset.lt_max'_of_mem_erase_max' (s : Finset ℕ) (H : s.Nonempty)
    (ha : a ∈ s.erase (s.max' H)) :
  a < s.max' H
```

The last lemma, at line 329, gives the updated strict threshold directly.
Different proofs of nonemptiness in `max'` are proof-irrelevant.

In [Finset/Lattice/Fold.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Lattice/Fold.lean):

```lean
Finset.sup_le_iff : s.sup f ≤ a ↔ ∀ b ∈ s, f b ≤ a
Finset.sup_le : (∀ b ∈ s, f b ≤ a) → s.sup f ≤ a
Finset.le_sup (hb : b ∈ s) : f b ≤ s.sup f
Finset.sup_empty : (∅ : Finset β).sup f = ⊥
```

Use upper bounds for every filtered prime and membership of max(S), with
f=id. Do not assert that the entire filtered prime-factor set equals S.

In [Finset/Filter.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Filter.lean):

```lean
Finset.mem_filter : a ∈ s.filter p ↔ a ∈ s ∧ p a
Finset.filter_eq_empty_iff :
  s.filter p = ∅ ↔ ∀ ⦃x⦄, x ∈ s → ¬ p x
Finset.filter_false_of_mem (h : ∀ x ∈ s, ¬ p x) :
  s.filter p = ∅
```

For x=D, `Nat.dvd_of_mem_primeFactors` proves every candidate fails the
filter predicate `fun p => ¬ p ∣ D`, so the pivot is zero.

## 4. Erasing a pivot, splitting products, and exact division

In [Finset/Erase.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Erase.lean):

```lean
Finset.mem_erase : a ∈ s.erase b ↔ a ≠ b ∧ a ∈ s
Finset.mem_of_mem_erase : b ∈ s.erase a → b ∈ s
```

The inequality is `a ≠ b`, in that order.

In [Group/Finset/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean),
lines 741–748, with a commutative monoid:

```lean
Finset.mul_prod_erase (s : Finset ι) (f : ι → M) (h : a ∈ s) :
  f a * (∏ x ∈ s.erase a, f x) = ∏ x ∈ s, f x

Finset.prod_erase_mul (s : Finset ι) (f : ι → M) (h : a ∈ s) :
  (∏ x ∈ s.erase a, f x) * f a = ∏ x ∈ s, f x
```

These are valid for naturals. Rewrite in the reverse direction to split the
original products at q. Do not use `prod_erase_eq_div` for this step: the
version in the same file belongs to a commutative-group section and is not a
natural-number division theorem.

The exact quotient API is confirmed by the selected repository's typed
source usage, rather than by fetching its upstream Lean-core definition:

```lean
Nat.mul_div_cancel' (h : q ∣ x) : q * (x / q) = x
Nat.le_of_dvd (hx : 0 < x) (h : q ∣ x) : q ≤ x
```

The preserved related reduction
`Erdos1052.erdos_1052.R5.H2.R2.H1.R1`, blob
`2ee35507a34033e6655db3d3290cac5e6b60120e`, explicitly types the first
identity for its quotient and uses the second for its 2*q divisibility bound.
This usage evidence fixes the argument order and equality orientation.

In [GroupWithZero/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/GroupWithZero/Defs.lean),
line 55:

```lean
mul_left_cancel₀ (ha : a ≠ 0) (h : a * b = a * c) : b = c
```

It requires `[Mul M] [Zero M] [IsLeftCancelMulZero M]`; naturals have the
needed instance. This cancels q after arranging both sides as q times the
remaining balance.

To prove x/q>0 without another quotient API, use x>0 and the exact identity:
if x/q=0, that identity gives x=0. This avoids depending on an uninspected
`Nat.div_pos` declaration. Once positivity is established, the comparison
x < x+x/q is ordinary linear arithmetic.

## 5. Induction and cardinal bookkeeping

Directly verified in [Finset/Card.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Card.lean):

```lean
Finset.eraseInduction [DecidableEq α] {p : Finset α → Prop}
    (H : (S : Finset α) → (∀ s ∈ S, p (S.erase s)) → p S)
    (S : Finset α) : p S

Finset.strongInductionOn {p : Finset α → Sort*} (s : Finset α) :
  (∀ s, (∀ t ⊂ s, p t) → p s) → p s

Finset.card_erase_add_one (h : a ∈ s) :
  (s.erase a).card + 1 = s.card

Finset.card_erase_lt_of_mem (h : a ∈ s) :
  (s.erase a).card < s.card
```

`eraseInduction` is at line 936 and is the most direct fit. For the alternative
strong-induction form, [Finset/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Basic.lean)
line 151 has

```lean
Finset.erase_ssubset (h : a ∈ s) : s.erase a ⊂ s
```

Keep x and L universally quantified inside the induction property. Otherwise
the hypothesis cannot be reused at the changed state (x+x/q,q).

## 6. Iteration: exact orientations

Independently read and hash-checked in
[Function/Iterate.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Logic/Function/Iterate.lean).
Git blob `48324196626b2d62726e7e89fad332133c62e604`;
SHA256 `bf42e948bbf3fae276cd05b8e53d1d143feec96f95d81675bee103010e210339`.

```lean
Function.iterate_zero_apply (f : α → α) (x : α) :
  f^[0] x = x

Function.iterate_succ_apply (f : α → α) (n : ℕ) (x : α) :
  f^[n.succ] x = f^[n] (f x)

Function.iterate_succ_apply' (f : α → α) (n : ℕ) (x : α) :
  f^[n.succ] x = f (f^[n] x)

Function.iterate_fixed {f : α → α} {x : α}
    (h : f x = x) (n : ℕ) :
  f^[n] x = x
```

The unprimed successor formula is at line 65 and is exactly the orientation
needed to apply the erased-support induction hypothesis at the advanced
input state. The primed formula is at 174 and applies f after the old iterate.
The fixed-point lemma at line 91 handles all empty-support iteration counts
once the advance is shown to fix (D,L).

## 7. Optional strict-product fallback

If a separate strict product comparison is retained, use the zero-aware
theorem in
[Order/BigOperators/GroupWithZero/Finset.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Order/BigOperators/GroupWithZero/Finset.lean):

```lean
Finset.prod_lt_prod
    (hf : ∀ i ∈ s, 0 < f i)
    (hfg : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i ∈ s, f i < g i) :
  (∏ i ∈ s, f i) < ∏ i ∈ s, g i

Finset.prod_lt_prod_of_nonempty
    (hf : ∀ i ∈ s, 0 < f i)
    (hfg : ∀ i ∈ s, f i < g i)
    (h_ne : s.Nonempty) :
  (∏ i ∈ s, f i) < ∏ i ∈ s, g i
```

These have natural-number instances and explicit positivity hypotheses.
The similarly named primed declarations in the Group/Finset order file use
ordered cancellative monoids; do not substitute them for natural products
with zero. This fallback is unnecessary with the recommended induction
organization.

## Remaining implementation cautions

- The API names and orientations above were read from the immutable sources;
  no R47 candidate has been elaborated, so local-let reduction and inference
  of the induction property still require the actual compiler.
- Preserve the exact target's strict threshold p<L and all support primes
  greater than two. The existing maximum-of-erased-support lemma supplies
  the next threshold without an extra arithmetic argument.
- Keep the filtered-support statement as subset inclusion plus membership of
  the maximum. The D=8, x=5, S={3,5} example remains the useful boundary check.
- Only `Nat.mul_div_cancel'` and `Nat.le_of_dvd` are documented here from
  selected-repository typed usage rather than their defining core file. The
  map deliberately avoids claiming that those declarations were read in
  Mathlib. No unverified convenience name is needed for the proof.
