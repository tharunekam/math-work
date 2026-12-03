# Exact coefficient search for MO 121687

This is research toward the full problem. Finite or sampled positive results in
this directory do not prove the universal claim. No mathematical counterexample
has been found by these runs, and no Lean submission is represented here.

## Coefficient identity

For nonnegative exponent vectors `e,m` of the same total degree,

`[y^m] ∏_j (y_0+...+y_j)^(e_j)`

equals

`∏_j choose(Σ_{i≥j} e_i − Σ_{i>j} m_i, m_j)`.

An out-of-range binomial coefficient is zero. Extract the last variable first:
it occurs only in the last prefix. Choosing its exponent leaves the rest as a
power of the previous prefix, which combines with that prefix's existing power.
Repeat downward. This proves the identity without symbolic expansion.

## Grouped input convention

`levels=(t_0,...,t_(q-1))` records how many original `x` variables are equal to each
successive active prefix. Each `t_j` is positive and their sum is `n`. The first
active original variable is `y_0`. An original coefficient with sparse support
is obtained by setting omitted `y` variables to zero; equal prefixes then group
into these multiplicities. `m` is the exponent vector on the active variables.

For example, `levels=(2,3,2)` means

`x=(u,u,u+v,u+v,u+v,u+v+w,u+v+w)`.

The original polynomial is homogeneous of degree `D=2n(n-1)`, so `sum(m)=D`.

## Integer normalization

The evaluators return coefficients `L,R` of

`Lpoly=(Σ_i x_i^n)^(2n-2)`

and

`Rpoly=∏_i (x_i^(2n-2)+(∏_{j≠i}x_j)^2)`.

The coefficient in the original normalized difference has the sign of

`2^n L − n^(2n-2) R`.

Every sign decision and coefficient is computed using exact Python integers.
Elapsed timings are the only floating-point quantities in logs.

## Polynomial-time dynamic programs

### Left side

Put `K=2n-2`. Choose how many of the K factors select each equal prefix. After
processing higher levels, a state `u` records the number of factors already
assigned there. Choosing `c` factors at the next level contributes

`choose(K-u,c) * t_j^c * choose(n(u+c)-M_above,m_j)`.

The last binomial is the suffix identity. The state depends only on `u`, not on
the entire previous composition. Complexity is `O(q K^2)` arithmetic steps.

### Right side

Choose the first summand in a subset S of the n factors. For `s=|S|<n`, each
original exponent is `b+2n*1_(i∈S)`, where `b=2(n-1-s)`. Fix s and process levels
downward with state `u`, the number of selected indices in higher blocks.
Choosing c of the next block's t indices contributes

`choose(t,c) * choose(b*T_tail+2n(u+c)-M_above,m_j)`.

The all-first-summand case duplicates the empty-subset monomial. The code adds
that term separately. The full sum is bounded by `O(q n^3)` arithmetic steps;
degree constraints often prune nearly all states.

## H2 reduction investigation

For fixed s write `2(n-1-s)=n*q+r`. The rounded contribution summed over all
s-subsets is

`e_s(A_0^2,...,A_(n-1)^2) * (∏A_i)^q * e_r(A_0,...,A_(n-1))/choose(n,r)`.

The s=0 term occurs twice. `h2_check.py` expands the generic chain
`A_i=z_0+...+z_i` with exact SymPy rational coefficients. This generic chain
tests arbitrary coefficientwise increasing nonnegative A by replacing each
increment z_i with a polynomial having nonnegative coefficients.

`h2_coefficients.py` instead tracks two counts, selected S and T indices, at
each level. Their local contributions are independent binomial counts, and
the suffix exponent is `q*T_tail+2*usedS+usedT`. Its common denominator is the
LCM of the relevant `choose(n,r)` values. The n=3 known failure is reproduced
exactly as coefficient `-7/648` at exponent profile `(0,4,0)`.

## Validation and coverage

- `validate_evaluator.py` independently compares the original evaluator with
  direct symbolic expansion: all 91 n=3 coefficients, 25 n=4 full-dimensional
  profiles, and 25 n=5 grouped profiles. All passed.
- `h2-dp-validation.json` records agreement with every nonzero symbolic H2
  coefficient for n=3,4,5 (12,80,490 coefficients).
- `multilevel-search.jsonl`: 840 sampled original-polynomial coefficients at
  n=7,8,9,10,12,16,20, including full-dimensional cases and four-to-eight levels.
  All were positive.
- `large-boundary-search.jsonl`: targeted original-polynomial samples at
  n=32,50,100 with four-to-six levels, high first-variable mass, and first
  exponents 0,1,2. Read the file/summary for exact completed counts; every row
  contains replay inputs and SHA-256 digests of the exact integer outputs.
- `h2-results.json` and `h2-results-7-8.json`: complete H2 generic-chain expansions
  n=4 through 8. Nonzero coefficient counts: 80,490,2997,18557,116272. None negative.
- `h2-random-search.jsonl`: 560 additional H2 profiles at n=9,10,12,16,20,24,32.
  All were positive.

## Reproduction

```sh
python3 validate_evaluator.py
python3 run_search.py --dimensions 7 8 9 10 12 16 20 --samples 120 --output multilevel-search.jsonl
python3 boundary_search.py --dimensions 32 50 100 --samples 600 --output large-boundary-search.jsonl
python3 h2_check.py 4 5 6 --output h2-results.json
python3 h2_check.py 7 8 --output h2-results-7-8.json
python3 run_h2_search.py --dimensions 9 10 12 16 20 24 32 --samples 80 --output h2-random-search.jsonl
```

These scripts do not acquire claims, modify shared control, invoke the Lean
checker, or publish submissions.
