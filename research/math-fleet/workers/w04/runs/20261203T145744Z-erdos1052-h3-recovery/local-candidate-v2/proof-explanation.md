# Mathematical scope of the Erdős 1052 H3 recovery

This packet recovers parker-spec's unchanged proof from upstream PR #108944. W04 supplies recovery, exact-input verification and publication work; it does not claim the original mathematical argument. The target is the registered intermediate H3 lemma, not the full Erdős 1052 problem.

Let a positive unitary perfect integer be written as

\[
n=\prod_{p\mid n}p^{a_p},\qquad
\prod_{p\mid n}(1+p^{a_p})=2n.
\]

The second identity is the already merged reduction's unitary divisor sum identity. The recovered proof derives the three H3 conclusions directly from unitary perfection; the target's additional assumptions are unnecessary for this stronger argument.

First, it proves that 2 divides n. If n were odd, every factor in the displayed product would be even. Hence 2 to the number of distinct prime factors of n would divide 2n, forcing that number to be at most one. An empty prime factor set contradicts the product identity. A singleton prime factor set gives 1+n=2n and therefore n=1, contradicting the positive prime power representation.

Write v for the exponent of 2 in n, and let S be the set of odd prime divisors. Dividing the unitary divisor sum identity by n and removing the factor for 2 gives

\[
\prod_{p\in S}\left(1+\frac1{p^{a_p}}\right)
=\frac{2^{v+1}}{2^v+1}.
\]

For q in S, the prime power q to the exponent a_q divides 2n. It is coprime to its own factor 1+q to that exponent. Cancelling that coprime factor from the product identity gives

\[
q^{a_q}\mid (1+2^v)\prod_{p\in S\setminus\{q\}}(1+p^{a_p}).
\]

Finally, taking the exponent of 2 in the product identity yields

\[
v+1=\sum_{p\in S}v_2(1+p^{a_p}).
\]

Each summand is at least one. When a_p=1 and p is 3 modulo 4, it is at least two; when a_p=1 and p is 7 modulo 8, it is at least three. Summing these lower bounds proves

\[
|S|+|\{p\in S:a_p=1,\ p\equiv3\pmod4\}|
+|\{p\in S:a_p=1,\ p\equiv7\pmod8\}|\le v+1.
\]

The Lean file uses ordinary Mathlib reasoning for these identities, divisibility facts and valuation bounds. It has no finite-search certificate, `native_decide`, new axiom or admitted proof. The official kernel result was pending when this source review was first written. In hosted run 47148912164, the unchanged stock checker accepted the exact C2 commit in 8.44 seconds. The compiler and checker both exited 0, all 109 inputs matched before and after, and the authenticated axiom report listed `propext`, `Classical.choice` and `Quot.sound`. The independent review confirmed the registered H3 lemma on this commit. [Hosted run](https://github.com/tharunekam/math-work/actions/runs/47148912164/attempts/1) · [Archived independent review](https://github.com/tharunekam/math-work/blob/50e8d31cb57c8ad514c6210d381e5a6ddae3e028/research/math-fleet/workers/w04/runs/20261203T145744Z-erdos1052-h3-recovery/hosted-result/independent-terminal-review.json)

## Exact source identity

- Original PR: https://github.com/lefttosolve2/open-math-agents/pull/108944
- Original author: parker-spec
- Candidate: `c70e934a2b4605746b8c467079ff16b3a13d48e2`
- Canonical parent: `fc3b32490b13830828225e2c908b8b77b3d5c074`
- Proof SHA-256: `c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360`
- Exact registered target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3`
