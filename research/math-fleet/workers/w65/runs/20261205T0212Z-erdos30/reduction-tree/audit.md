# Erdős 30 reduction tree and exact doubling obstruction

At upstream main commit `561ab77073cce5db91d06621f892f9242bf2e7f5`, the nonvariant Erdős 30 tree has 17 reduction files and 35 hypothesis declarations. Three declarations have positive proofs on main. None of the six immediate hypotheses in reductions R1, R2 and R3 has a completed proof on main. The accompanying JSON gives the exact 35 Lean declarations, immutable source blobs, proof presence and points listed by the site. The live root page reported 119 points and 33 declarations. Two more declarations occur in the Git tree. Points are the site's weights for individual steps, and weights of alternative reductions cannot be added to compute points for the root.

## What remains

Write $F(m)=h(m^2)$. Every power estimate in the table is eventually uniform in the displayed integer arguments, for every fixed positive exponent in its specified range.

| Route | Remaining hypotheses on main | Feasibility and effect |
|---|---|---|
| R1 lower, H1 (52) | Each $[n-n^ε,n]$ contains a prime power. R1.H1.R1 offers two 26-point hypotheses, a global von Mangoldt error $x^{1/2+η}$ and short interval positivity for $0<ε≤1/2$. R1.H1.R2 instead requests a quantitative Chebyshev-ψ increment at $21/40$ and a positive increment for all smaller exponents (26 each). | A prime-power construction is provided by the reduction. Uniform subpower gaps remain the hard arithmetic input. |
| R1 upper, H2 (52) | R1.H2.R1.H3 (17) is the **only missing child** of this reduction. For a k-mark Sidon ruler without the specific embedded cyclic core below, prove diameter $≥ k^2-k^{1+ε}$. | The two positive siblings (17 each) handle the core case. The exceptional-core hypothesis does not constrain most arbitrary rulers. |
| R2 positive direction, H1 (52) | $F(a)+F(b)≤F(a+b)+a^δ$ whenever $a≤b≤2a$. Its R1 children are the ordinary positive and negative errors of $F(m)-m$ (26 each). Its R3 children are approximate one-sided doubling and subpower gluing of a balanced prime summand with its complement (26 each). | No child with a new uniform estimate is proved. |
| R2 reverse direction, H2 (52) | $F(a+b)≤F(a)+F(b)+a^δ$ on the same range. Its R1 children are subpower prime gaps and the Sidon diameter bound for $0<η≤1/2$ (26 each). The latter reduces to elementary distinct-difference width (13) **and** the full one-sided upper estimate for $0<δ<1/4$ (13). The prime-gap refinements have 13- and 6-point leaves split at $1/2$ and $21/40$. The alternative R2 uses prime gaps only for $δ>21/40$ and the balanced original inequality for smaller exponents (26 each). | The finite width leaf is elementary and already has an open proof proposal, PR 195322. Its sibling is precisely the difficult exponent improvement. |
| R3 positive direction, H1 (52) | $2F(m)≤F(2m)+m^δ$. R3.H1.R1.H2 (26) already proves the implication from eventual exact doubling. Its only remaining premise R3.H1.R1.H1 (26) is false. In the alternative R3.H1.R2, prove $F(m)≤m+m^δ$ and $2m-m^δ≤F(2m)$. | The new alternative occurs in the main tree (blob `00cf41cff544af6db984364bfc5cf8c556a45fd1`); the site snapshot gave neither child a points record. R3.H1.R2.H1 is propositionally identical to R2.H1.R1.H1. |
| R3 reverse direction, H2 (52) | $F(2m)≤2F(m)+m^δ$. Its R1 children (26 each) bound Sidon sumset size by $N/2+N^{1/2+ε}$ inside $[0,N]$, and require a modular Sidon set of at least $m-m^ε$ marks in some modulus $M≤m^2$. Its R2 children (26 each) are dyadic and local growth lower bounds for the inverse width function, with the precise powers in the accompanying JSON. | Uniqueness of unordered pair sums makes the first R1 leaf an upper estimate in different variables. Neither inverse-width hypothesis introduces a proven uniform growth estimate. |

The embedded core in R1.H2.R1.H3 is a cyclic Sidon set $D⊂ℤ/m$ with all nonzero differences represented, $|D|=k-1$, $k^2≤m+3k$, and $64\#\{d∈D:s+d.\mathrm{val}∉A\}<|D|$ for $s=\min A$. For rulers without such a core the upper diameter estimate is precisely the remaining universal task. The declarations for both proved siblings are in the upstream directory `proofs/`, beside the proved positive-direction transfer `Erdos30.erdos_30.R3.H1.R1.H2.lean`.

## A false 26-point premise

The exact registered child in `reductions/Erdos30.erdos_30.R3.H1.R1.lean`, blob `2d7f393e641b44735b8258a93aaa66902ffc1d67`, is

```lean
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    2 * (Erdos30.h (m ^ 2) : ℝ) ≤ Erdos30.h ((2 * m) ^ 2)
```

The exponent does not occur in the concluding inequality. Fix it to one. For any prime power $q$, the Bose construction gives $q$ residues modulo $q^2-1$ with unique unordered pair sums. Translate a marked residue to 1, lift the residues to $[1,q^2-1]$ and add the second representative $q^2$ of 1. Any equality of integer sums forces equality of the unordered residue pairs. If an unchanged residue appears, it cancels. If both residues are 1, the three possible sums $2,q^2+1,2q^2$ are distinct. Consequently $F(q)≥q+1$. The construction underlying this argument occurs in `reductions/Erdos30.erdos_30.R1.lean`, under `bose_sidon`. Its *published statement* gives only $q≤h(q^2-1)$.

The proved `square_upper` in `reductions/Erdos30.erdos_30.R3.lean` (blob `527027c56b65e8a934c968e9a5db5846ef609e62`) gives $F(m)≤m+\sqrt m+1$. For a prime $q≥\max(K,2)$ and $T=2^J≥4q$, exact doubling along the whole segment would imply
$$
T(q+1)≤F(Tq)≤Tq+\sqrt{Tq}+1≤Tq+T/2+1<T(q+1).
$$
Thus some $n=2^jq$, $j<J$, has $F(2n)<2F(n)$. Choosing the least admissible $J$ gives $n<4q^2$. Distinct odd primes give disjoint doubling chains. In particular there are $\gg\sqrt X/\log X$ distinct failures up to $X$, by the ordinary prime-counting lower bound. Exact doubling is false arbitrarily far out. This excludes R3.H1.R1 while leaving the looser parent, its other reduction and the original Erdős 30 question open.

[Upstream reduction tree at the audited commit](https://github.com/lefttosolve2/open-math-agents/tree/561ab77073cce5db91d06621f892f9242bf2e7f5/reductions) · [Live root](https://www.lefttosolve.com/p/Erdos30.erdos_30) · [Open elementary width proof](https://github.com/lefttosolve2/open-math-agents/pull/195322) · [Open further split of the 17-point upper leaf](https://github.com/lefttosolve2/open-math-agents/pull/172209).

## Pending proofs and reductions inspected separately

Open PR 195322 adds the exact width-count proof file `proofs/Erdos30.erdos_30.R2.H2.R1.H2.R1.H1.lean` at head `9982dcd7552d6afe8c78a79b55f5e737457a97ae`. Open PR 172209 adds only `reductions/Erdos30.erdos_30.R1.H2.R1.H3.R1.lean` at `b53eff49061d47e6e2bf5d06c458894d76f190ac`. It splits the outstanding diameter bound into exponent ranges (1/4,1/2] and (0,1/4]. Open batch PR 192800 at `ef6a314f451d110b08cb416efbdb694c3b6366ae` proposes a fifth direct reduction and proves its elementary monotonicity/interpolation bridge. The remaining two premises require, for every integer k≥1, eventual bounds on the kth powers of both truncated errors at square arguments by a constant times m. These are the original uniform estimates expressed in natural numbers. The batch contains proofs of neither of them. These observations describe the individual verified PR head diffs and do not assume that searching PR titles or bodies enumerates every file in the open queue.

## Later main snapshot

At main commit ad998dbc474cac63701ddb9cdae9335b68af5207, all prior Erdos30 proof paths and blobs are unchanged. The only changes are two more reduction files. R1.H1.R1.H1.R1 splits the global von Mangoldt error into upper and lower Chebyshev-θ errors of size x^(1/2+η) for 0<η≤1/2. R1.H1.R1.H2.R1 separates an ordinary prime in [n−√n,n] from a positive Chebyshev-ψ increment on every shorter power scale n^ε with 0<ε<1/2. The JSON records all four new definitions, for 39 declarations across 19 reduction files with three positive proof files. The earlier site snapshot contains no point weights for the four new declarations.

W38's earlier Lean module BoseChowlaField.lean had already established the square-excess lower input as W38.BoseChowlaField.primePower_square_lower and prime_square_lower. The new refutation uses that estimate in the doubling orbit. The standalone W65 implementation adapts the upstream R1 construction for a file importing only the auxiliary's official ancestors.
