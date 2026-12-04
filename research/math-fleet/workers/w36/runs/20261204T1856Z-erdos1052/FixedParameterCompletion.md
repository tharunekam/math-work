# Certified completion for a fixed binary exponent and repeated background

Status: research-tool design and source audit. No new algorithm has been implemented or Lean-verified in this note. The arithmetic procedure is sound in principle once the proof obligations below are discharged. It decides a fixed parameter pair; it does not supply a bound on the parameter space.

## Exact input and invariant

Fix `a>=1` and an odd positive repeated background

\[
c=\prod_{r\in R}r^{e_r},\qquad e_r\ge2,
\qquad D=\prod_{r\in R}(r^{e_r}+1)=\sigma^*(c).
\]

The primes in `R` are distinct. An unknown simple component is a finite set `S` of odd primes disjoint from `R`. Its equation is

\[
A_0\prod_{p\in S}(p+1)=B_0\prod_{p\in S}p,
\quad A_0=(2^a+1)D,\quad B_0=2^{a+1}c. \tag{1}
\]

Use a state `(F,A,B)`, where `F` is the set already forced into `S`, `A,B` are positive coprime naturals, and a remaining set `T` must satisfy

\[
A\prod_{p\in T}(p+1)=B\prod_{p\in T}p. \tag{2}
\]

All primes of `T` must be odd and avoid both `R` and `F`. With largest-prime selection, every later selected prime is strictly smaller than the previous one. The key correctness invariant is an equivalence between solutions of (1) and the unions `F union T` arising from solutions of (2), including these support restrictions.

The required abundance is `B/A`. Thus the left coefficient `A` is the denominator of the required abundance, even if an implementation calls it the numerator of the reciprocal residual ratio. Keeping the equation in integer cross-product form avoids this naming ambiguity.

## Safe steps

1. **Normalize.** Divide `A,B` by their positive gcd. Cancellation preserves (2) in both directions and gives `Nat.Coprime A B`.
2. **Force numerator support.** Coprimality and (2) imply `A | product T`. Therefore `A` is odd and squarefree, and every prime dividing it belongs to `T`.
3. **Reject a proved obstruction.** Reject if `A` is even, has a prime-square divisor, or contains a prime of `R union F`. A residual prime already in `c` is a contradiction, not an exemption: its full fixed repeated budget was already included in `B` and canceled during normalization. Testing this before gcd cancellation can be wrong.
4. **Handle the unit case.** If `A=1`, any solution has `T` empty. The state succeeds exactly when `B=1`. A nonempty odd-prime set cannot have integer abundance, because its largest prime divides none of its successor factors.
5. **Force the largest prime.** Otherwise, let `p` be the largest prime factor of `A`. The largest-prime lemma shows `p=max(T)` for every possible completion. It is forced and has exponent exactly one in `A`.
6. **Remove it exactly.** Write `A=p*C`. Erasing `p` from `T` and canceling `p` transforms (2) into

   \[
   C(p+1)\prod_{q\in T\setminus\{p\}}(q+1)
   =B\prod_{q\in T\setminus\{p\}}q.
   \]

   Add `p` to `F`; replace the coefficients by `A'=(A/p)(p+1)` and `B'=B`; gcd-normalize again.

An optional rejection is available when the residual target is at most one but a nonempty completion is forced. Another optional parity rejection is that a nonempty set makes its successor product even, so a reduced odd `A` requires an even `B`. Neither shortcut is needed for the core argument.

## Why the descent terminates

After the squarefree check, removing the largest prime `p` removes its only occurrence in `A`. All prime factors of `A/p` are smaller than `p`. Every odd prime factor `q` of `p+1` satisfies `q< p`: the quotient `(p+1)/q` is an even positive integer, hence at least two. Gcd normalization cannot introduce a new prime.

Thus the largest odd prime of the next nonterminal state is strictly smaller. If a factor two survives normalization, the parity obstruction terminates the branch. No prime can be selected twice. This gives a well-founded, deterministic descent for each fixed pair `(a,c)`.

The same largest-prime argument proves that every prime of the initial completion is at most the largest prime factor of the initial reduced `A`, and in particular at most `A`. This makes each fixed-parameter problem finite before running the procedure. It leaves `A`, and hence this bound, dependent on `a` and `c`.

## Small exact traces

For `a=1,c=9`, the unreduced coefficients are `(A0,B0)=(30,36)`. Their reduction is `(5,6)`. Force 5, update to `(6,6)`, and reduce to `(1,1)`. The simple set is `{5}`, giving `2*9*5=90`. Rejecting the prime 3 before the initial gcd cancellation would wrongly discard this valid example.

For `a=2,c=1`, start at `(5,8)`. Forcing 5 gives `(6,8)`, reduced to `(3,4)`. Forcing 3 gives `(4,4)`, reduced to `(1,1)`. The result is `{3,5}`, giving 60.

For `a=3,c=1`, the reduced coefficients are `(9,16)`. The square divisor `3^2|9` proves that no simple-prime completion exists. The arbitrary-odd-factor chain `{3,5,9}` from `BinaryChainBoundary.lean` is rejected precisely because it cannot be a simple-prime support.

## Requirements for proof-producing tooling

A sound exploratory program can use exact Python integers, but a returned status is not itself a Lean proof. A certified interface needs the following facts or certificates:

- **Input factorization:** a certified prime-power factorization of `c`, positive odd primes, exponents at least two, and the correct successor product `D`.
- **Normalization:** exact positive gcds and preservation of the balance equivalence.
- **Prime support:** the lemma `A | product T` and its oddness, squarefreeness, and forbidden-support consequences.
- **Largest-prime forcing:** every nonempty completion has largest member equal to the largest prime factor of reduced `A`.
- **Step equivalence:** erasing the forced prime preserves the residual equation, and reinserting it reconstructs the previous equation and the support constraints.
- **Termination:** a strict decrease of the largest odd numerator prime, with special terminal treatment of residual powers of two.
- **Terminal correctness:** `(1,1)` is exactly the empty remaining completion; each rejection reason proves no remaining completion exists.
- **Final upstream bridge:** a successful simple set must be disjoint from `c`, contain distinct odd primes, and reconstruct the actual prime-power factorization of `n=2^a*c*product S`. The exact divisor-product equivalence then yields upstream `Erdos1052.IsUnitaryPerfect n`.

Full factorization at a step is the simplest way to certify the largest factor. An incomplete factorization must not identify a merely probable prime as certified or claim that a known factor is largest without controlling the cofactor. A square-divisibility or forbidden-prime obstruction can sometimes be certified without finishing the entire factorization. A factorization timeout is **inconclusive**, not a no-solution certificate.

For a successful output, a separate direct kernel proof of the final factorization and balance can certify the number without trusting the search implementation. For a negative output, the entire forced-step chain and terminal contradiction need soundness proofs; merely failing to discover a completion is insufficient.

The collection of checked `(a,c)` pairs must remain explicit. Testing a bounded rectangle yields results only for that rectangle. No inference to unbounded binary exponents or arbitrary repeated backgrounds is justified by this procedure.

## Upstream provenance and existing equivalents

The primary upstream source already contains the key generic mathematical results. At upstream main commit `d5cdc11c63221c48cfcd6d0808c0b1659a96069c`, the file

`reductions/Erdos1052.erdos_1052.R2.lean`

has SHA-256 `d22ada805ea361664505630e17ebba79bddbf2f84bfce4b5f2f684668f135539`. Its namespace `OMA.R_Erdos1052_erdos_1052_R2` contains:

| Existing theorem | Exact relevant content |
| --- | --- |
| `max_not_dvd_shift` | The maximum of a nonempty finite set of odd primes divides none of its successor product. |
| `max_dvd_denominator` | In the displayed balance `u*product(1+p)=v*product p`, the largest support prime divides `u`. No reducedness assumption is needed. |
| `largest_reduced_denominator` | For positive `u` and coprime `u,v`, the largest support prime belongs to `u.primeFactors` and bounds every prime in that factorization. |
| `support_bound` | With `u>0`, every support prime lies in `Finset.Icc 3 u`. |
| `equal_support_of_cross_product` | Equal abundances of two finite odd-prime sets force equal sets. |
| `unique_squarefree_completion` | For any fixed nonzero `u` and arbitrary `v`, at most one odd-prime set satisfies the balance. |

The source explicitly describes the deterministic decreasing-prime procedure in the comment immediately preceding `largest_reduced_denominator`. These are existing upstream results. Our independently verified `SimplePrimeUniqueness.lean` and this proposed procedure must not be described as new mathematics.

The same upstream reduction leaves fixed-repeated-background finiteness over exponents as hypothesis `H2`. Its `main` combines that hypothesis with a separate bound on repeated backgrounds (`H1`) to prove the root. In particular, the support bound and uniqueness theorems in that file are not themselves a proof of `H2`.

Permalink: <https://github.com/lefttosolve2/open-math-agents/blob/d5cdc11c63221c48cfcd6d0808c0b1659a96069c/reductions/Erdos1052.erdos_1052.R2.lean>.

Additional inspected upstream examples show related established machinery: `proofs/Erdos1052.erdos_1052.R2.H2.R4.H2.R2.H1.lean` constructs a replacement forest by recursion on prime factors of `p+1`; a specialized exponent-eleven proof contains a recursive Boolean completion checker with soundness theorems. Neither inspection establishes that a ready-made generic gcd-normalized completion program with a complete certified input/output interface is already present. No novelty claim is made from this limited implementation search.

## Audit boundaries

The initial keyword inventory covered 4,182 problem-1052 proof files at local checkout `63f27075cfded77d0dadcdac59b3e8782c48f667`, finding 3,508 matching lines in 884 files. Selected relevant blobs, including the exact root `R2` reduction, were then read at the newer main commit above. This was a targeted source audit, not a fresh compiler audit of those upstream files or an exhaustive review of every algorithm implementation.

`UnitaryStructure.review.json` separately records a fresh compiler and axiom audit of our exact-upstream structural bridge. That review does not validate the exploratory completion program, which is outside its source.
