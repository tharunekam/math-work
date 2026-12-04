# Two stronger bounds for the exponent-seven search

## Scope and provenance

These are ordinary mathematical derivations and bounded numerical experiments for the claimed exponent-seven descendant. They do not prove the descendant or the root finiteness conjecture. The v4 generator uses the bounds experimentally; neither new rule is yet part of a kernel-verified checker.

The search framework and existing `B(q)=(q+1)/(q-1)` path estimate come from the credited `@nocluetoday` PR #52334, head `437342f54bc5f1b4e2771b7175215298c7bbe742`, whose source is retained as `audit/e5-pr52334.lean`. The original root search model is frozen as `generator/sharp_model_base.py`, SHA256 `4dae422916931f1799a274e513c531050232d1b18abebaeaaf708bf164d482d5`. The generic accepted `path_bound` lemma in ancestor `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean` uses exactly the edge orientation below. The new derivations are not accompanied by a novelty claim.

## 1. A mod-five potential when no factor-of-three budget remains

Let `X` be the already known simple primes. Assume the complete valuation balance implies that every remaining simple prime `q` has `3 ∤ q+1`. Since these primes are different from three, every remaining prime is congruent to one modulo three. This condition must hold for **both endpoints** of every edge to which the following argument is applied; it is not sufficient that a known prime in `X` has that residue.

For two remaining primes `q,p` with `q | p+1`, write `p+1=mq`. They are odd, so `m` is even. As both are one modulo three, `m` is two modulo three. Consequently

`m = 2, 8, 14, 20, ...`.

Every remaining prime is at least seven and is different from five. Define

| `q mod 5` | `alpha(q)` | `beta(q)=(q+1)/(q-alpha(q))` |
|---|---:|---:|
| 1 | 1 | `(q+1)/(q-1)` |
| 2 | `4/7` | `7(q+1)/(7q-4)` |
| 3 | `1/7` | `7(q+1)/(7q-1)` |
| 4 | `11/14` | `14(q+1)/(14q-11)` |

All denominators are positive. Because `0 < alpha(q) ≤ 1`,

`1+1/q ≤ beta(q) ≤ B(q)`.

The required edge inequality is

`(1+1/q) beta(p) ≤ beta(q)`.

### Residue one

Here `beta(q)=B(q)`. The usual inequality follows from `p≥2q-1`, the monotonicity of `B`, and

`(1+1/q) B(2q-1)=B(q)`.

### Residue three

The possibility `m=2` would make `p=2q-1` divisible by five. This is impossible because `p` is a prime different from five. If `m=8`, then `p` is again three modulo five and direct substitution gives the exact identity

`(1+1/q) [7(8q)/(7(8q-1)-1)] = 7(q+1)/(7q-1)`.

All other permitted multipliers are at least fourteen. In that case

`(1+1/q) beta(p) ≤ (1+1/q) B(14q-1) = 7(q+1)/(7q-1)`.

### Residue two

If `m=2`, then `p` has residue three, and

`(1+1/q) [7(2q)/(7(2q-1)-1)] = 7(q+1)/(7q-4)`.

Otherwise `m≥8`, giving the upper bound `4(q+1)/(4q-1)`. This is no larger than `7(q+1)/(7q-4)`, since cross multiplication reduces the comparison to `28q-16 ≤ 28q-7`.

### Residue four

If `m=2`, then `p` has residue two, and

`(1+1/q) [7(2q)/(7(2q-1)-4)] = 14(q+1)/(14q-11)`.

Otherwise `m≥8`. The same bound `4(q+1)/(4q-1)` is at most `14(q+1)/(14q-11)`, by `56q-44 ≤ 56q-14`.

This proves the edge inequality in every possible residue class. Applying the accepted path-product argument gives `product(1+1/p)` along a remaining-prime path at most `beta(q)` at its least prime `q`. No unproved statement about arbitrarily long prime chains is being used.

### A safe finite candidate envelope

The function `beta` is not monotone across residue classes. In particular, evaluating it at the first candidate without accounting for its residue would be unsound. For an open-root class `r`, a cutoff `L`, and a finite search window `[L,V)`, use

`W_r = max({B(V)} ∪ {beta(p) : p is an enumerated non-skipped candidate, r | p+1})`.

An actual class root below `V` appears among the candidates. An actual root at least `V` satisfies `beta(p)≤B(p)≤B(V)`. Thus `W_r` is a valid rational upper bound. The prototype compares rational values by integer cross multiplication and multiplies the resulting numerator/denominator pairs. Composite candidates retained by the filter can only make this maximum less sharp. The implementation assigns residue zero the conservative value `B`; an actual remaining prime cannot have that residue.

This rule is enabled only when the residual three-budget is zero. It does not replace the existing general `H` bound for three-bottom classes.

## 2. An odd-exponent Mersenne tail, valid beyond the zero-budget case

In the pure-two-bottom class, a remaining prime `q` has `q+1=2^b`. It is different from three. If `b` were even, `q` would be divisible by three; hence `b` is odd. The exponents of distinct roots therefore differ by at least two. After sorting the roots, consecutive values satisfy

`q_next ≥ 4q+3`.

This argument only concerns actual roots, which are primes. A finite candidate list may conservatively retain additional composite values.

Set

`C(q)=3(q+1)/(3q-5)`.

For `q>3`, both `B` and `C` are positive and decreasing, and `C(q)≥1`. Direct multiplication proves

`B(q) C(4q+3) ≤ C(q)`.

After cancelling positive factors, this is precisely

`(q+1)(3q-5) ≤ (q-1)(3q+1)`;

the right side minus the left side is four. Induction over a finite increasing list of roots now bounds its product of `B` weights by `C` of its least root. For an empty list the product is one. If every actual root is at least the candidate cutoff `t>3`, monotonicity gives

`product B(q) ≤ C(t)=3(t+1)/(3t-5)`.

Thus the old tail `(t+1)/(t-3)` can be replaced by this smaller rational expression. This refinement needs no zero-three-budget hypothesis. The structural step that the selected class has `q+1` a power of two is still required from the existing class construction.

## 3. Numerical measurements, not verification receipts

The frozen v3 driver uses the `H` three-bottom potential, `V=16U`, and eight-bit upward cutoff quantization. Four fresh full-case runs reached 20,000 nodes each, and all remained incomplete. The root branch sets for the seventeen and High cases shrink, but none of the first root children completed within this cap. Exact configurations, pending paths, and source hashes are in `generator/fullcase_h3_20000.summary.json` and its companion manifest.

For a controlled comparison, twelve disjoint already completed small subtrees were selected from the original fixed-case prefixes. Every new configuration completed each subtree. The selected states and full results are retained in `generator/zero_mod5_comparison.json`:

| Configuration | Total visited nodes |
|---|---:|
| H bound, window 16, eight-bit cutoff | 1323 |
| Add zero-budget mod-five potential | 1125 |
| Add odd-exponent Mersenne tail | 1218 |
| Add both refinements | 1022 |

These are reductions of approximately 15.0%, 7.9%, and 22.8% on this fixed sample. Eight initial sample states have zero remaining budget; four have budget one and can reach zero in descendants. These percentages are not estimates of the full-case tree size. The v4 model is frozen separately from v1–v3 and records all enabled rules in every durable checkpoint. Full-case experiments with both new rules remain untrusted until corresponding Lean soundness and certificate checks succeed.

## Remaining work before any use in a submitted theorem

1. Formalize the zero-budget consequence for every remaining prime and the mod-five edge inequality, if the measured benefit justifies its more complicated class envelope.
2. Formalize the simpler pure-two tail and connect it to the existing exact class definition.
3. Update the checker with explicit hypotheses and retain the original candidate coverage proof.
4. Generate a complete bounded certificate, decode it, and check every chunk in Lean with the allowed foundational axioms only.
5. Recheck the exact descendant signature and final source-size limit. None of these experiments establishes the original root conjecture.
