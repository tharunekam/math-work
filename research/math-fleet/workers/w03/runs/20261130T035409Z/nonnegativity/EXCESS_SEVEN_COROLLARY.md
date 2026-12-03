# A086811: positivity at excess seven for every even cycle count

Date: 2026-11-30 UTC. Scope: complementary ordinary mathematics for `tharunekam/open-math-agents`, with no remote writes or full-target claim. This separate corollary preserves both frozen reports `LOG_MOMENT_REDUCTION.md` and `FIXED_EXCESS_DIAGONALS.md` unchanged.

## Theorem

With exactly the finite catalog normalization and cycle contributions `Q_{r,n}` used in those reports,

\[
\boxed{Q_{r,r+7}>0\quad\text{for every even integer }r\ge2.}
\]

Together with the prior universal strip theorem, this gives `Q_{r,r+e}>0` for every even `r>=2` and every integer `0<=e<=7`. In particular, the complete normalized coefficient `e_n`, and therefore the catalog quantity `b(n,q)`, is positive for `2<=n<=11` and every prime `q>n`.

This result does not prove nonnegativity at every index or for every cycle component. The finite identities used below are stated explicitly; the quantification over all even cycle counts follows from the algebraic argument, not from a numerical range. No novelty or Lean-verification claim is made.

## 1. Coefficients for the fifteen excess partitions

For a partition of excess seven, let its non-one parts be `k_1,...,k_s`, where `sum(k_i-1)=7`. Define

\[
W(k_1,\ldots,k_s)=
\frac{\displaystyle\prod_{p\mid\operatorname{lcm}(k_i)}
\frac{p+(-1)^{\nu_p}(p-1)^{\nu_p}}{p+1}}
{\displaystyle\prod_i k_i\prod_jm_j!},
\qquad \nu_p=\#\{i:p\mid k_i\},
\]

where `m_j` is the multiplicity of the non-one part `j`. These are the weights in equation (12) of `FIXED_EXCESS_DIAGONALS.md`. Direct substitution gives the complete table:

| Non-one parts | s | W |
|---|---:|---:|
| 8 | 1 | 1/24 |
| 2, 7 | 2 | 1/336 |
| 3, 6 | 2 | 7/216 |
| 4, 5 | 2 | 1/360 |
| 2, 2, 6 | 3 | 1/576 |
| 2, 3, 5 | 3 | 1/2160 |
| 2, 4, 4 | 3 | 1/192 |
| 3, 3, 4 | 3 | 7/864 |
| 2, 2, 2, 5 | 4 | 1/4320 |
| 2, 2, 3, 4 | 4 | 1/1152 |
| 2, 3, 3, 3 | 4 | -5/3888 |
| 2, 2, 2, 2, 4 | 5 | 1/4608 |
| 2, 2, 2, 3, 3 | 5 | 7/10368 |
| 2, 2, 2, 2, 2, 3 | 6 | 1/138240 |
| 2, 2, 2, 2, 2, 2, 2 | 7 | 1/1935360 |

Grouping by `s` gives

\[
(B_1,\ldots,B_7)=
\left(
\frac1{24},\frac{577}{15120},\frac{67}{4320},
-\frac{29}{155520},\frac{37}{41472},
\frac1{138240},\frac1{1935360}
\right).
\tag{1}
\]

The only negative coefficient is `B_4`. In particular, this theorem does not assume the false stronger assertion that every grouping by the number of non-one parts is nonnegative.

## 2. When the generic formula remains valid without a one

For even `r>=8`, every partition of `r+7` into `r` positive parts has a one. The fixed-excess formula therefore gives

\[
Q_{r,r+7}=\sum_{s=1}^{7}\frac{B_s}{(r-s)!}.
\tag{2}
\]

For `r=4` and `r=6`, some patterns can have no one. Nevertheless, the same local factors remain valid whenever the greatest common divisor of the full tuple of parts is one. Indeed, at every prime `p` at least one part then has `p`-valuation zero, making all local exponents `a>=2` vanish in the Ramanujan moment. The remaining local values yield the same displayed weight `W`. A literal part equal to one is sufficient but unnecessary for this calculation.

Every partition of 11 or 13 into at least two positive parts has greatest common divisor one. Its greatest common divisor divides the prime total and is smaller than that total, so it cannot be that prime. Thus, for both `r=4` and `r=6`,

\[
Q_{r,r+7}=\sum_{s=1}^{r}\frac{B_s}{(r-s)!}.
\tag{3}
\]

Terms with `s>r` are absent, not interpreted using a factorial of a negative integer. This handles all cases not covered by (2), except `r=2`.

## 3. Exact absorption of the one negative coefficient

For every even `r>=6`, both the fourth and fifth terms occur, and

\[
\frac{B_4}{(r-4)!}+\frac{B_5}{(r-5)!}
=\frac{B_4+(r-4)B_5}{(r-4)!}.
\]

Since `r-4>=2` and `B_5>0`,

\[
B_4+(r-4)B_5\ge B_4+2B_5
=\frac{497}{311040}>0.
\tag{4}
\]

Every other coefficient that occurs is positive. Equations (2)–(4) therefore prove `Q_{r,r+7}>0` for all even `r>=6`.

At `r=4`, combine the third and fourth terms instead:

\[
\frac{B_3}{(4-3)!}+\frac{B_4}{(4-4)!}
=B_3+B_4=\frac{2383}{155520}>0.
\]

The first and second terms are positive, proving `Q_{4,11}>0`. For reference, the exact exceptional values are

\[
Q_{4,11}=\frac{45013}{1088640},\qquad
Q_{6,13}=\frac{9281}{1741824}.
\]

Finally, `r=2` is the unconditional positive quadratic theorem from Section 4 of `LOG_MOMENT_REDUCTION.md`, applied at `n=9`. This exhausts all even `r>=2` and proves the theorem.

For the stated complete-coefficient corollary, use

\[
e_n=\sum_{\substack{2\le r\le n\\r\text{ even}}}Q_{r,n}.
\]

When `2<=n<=11`, the quadratic term is positive. Every other occurring even `r` is at least four, so its excess satisfies `0<=n-r<=7` and its contribution is positive by the combined strip theorem. The normalizing multiplier from `e_n` to `b(n,q)` is positive.

## Reproducibility and attribution

The accompanying `excess_seven_certificate.py` checks all fifteen rational table entries, both absorption identities, and the two exceptional cycle-count formulas against the original general-valuation moment implementation. Its output is `excess_seven_certificate.json`. It makes no universal assertion from finite testing.

This short extension was suggested independently by the mathematical reviewer `/root/github_triage` after reviewing the earlier reports, and its proof was checked by `/root/integrality_review`. It is kept separate from the frozen reports so their prior source hashes and review scope remain intact.

Dependency hashes:

- `LOG_MOMENT_REDUCTION.md`: `6fbc2791fe7355a791dbd7a049ad5f3facd587e774e6f16c4ae7950a03b0e17f`.
- `FIXED_EXCESS_DIAGONALS.md`: `e10a4f2b2d88488177c1d18ca89c7f683f7279f8fd847a294f989aa8c5330d9e`.

The eventual-positivity threshold at excess seven in the fixed-excess report remains a valid sufficient bound. The present argument strengthens it to every even cycle count by using the particular coefficient signs and the two exceptional prime totals.
