# Linear length amplification by overlapping interval localization

Written mathematical argument; not a Lean check, stock verdict, or solution of the unrestricted prize problem. This improves the k-dependence of the fixed-pattern argument in PatternThinning.md, without a divisor multiplicity loss.

## Finite localization lemma

Let T be a fixed set of at least two nonnegative integer indices, min T=0, max T=L>=1. Assume that for every finite integer set B, the number of distinct positive d with a translate of d*T in B is at most C |B|^a, where a>=1 and C>0. Let A contain a k-term progression of each of the m>0 directions in D, with arbitrary starts. Assume k>=L+1. For every integer s>=1 with D subset [s,2s], one has

    |A| >= floor(k/(L+1)) m^(1/a) / (4 C^(1/a)).       (1)

Proof. Put Q=floor(k/(L+1)), W=2(L+1)s. In the row x_d+jd take the Q copies of T anchored at x_d+h(L+1)d, for 0<=h<Q. All their indices lie in [0,k-1]. Divide Z into disjoint W-slot blocks I_i=[iW,(i+1)W), indexed by all integers. Every copy anchored in I_i lies entirely in I_i union I_(i+1): its span is Ld<=2Ls<W. Define B_i=A intersect (I_i union I_(i+1)), and D_i as the directions of copies anchored in I_i. Consecutive anchors of a row are spaced at least (L+1)s=W/2, so at most two anchors of that row belong to a given I_i (three would span at least W). Thus sum_i |D_i|>=mQ/2. Each point of A lies in at most two of the sets B_i, so sum_i |B_i|<=2|A|. The fixed-pattern assumption gives |B_i|>=(|D_i|/C)^(1/a), and |D_i|<=m implies |D_i|^(1/a)>=|D_i| m^(1/a-1). Summing over the finitely many indices with a copy gives 2|A|>=C^(-1/a) m^(1/a-1) mQ/2. This proves (1), without restrictions on the signs or sizes of the starts.

For arbitrary D subset [1,n], partition into dyadic bands [2^j,2^(j+1)), 0<=j<=floor(log_2 n). Apply (1) to a band with at least m/(1+floor(log_2 n)) directions. For D=[1,n] use just the band [ceil(n/2),n], which has at least n/2 directions. Consequently for full directions, |A| >>_T k n^(1/a); for arbitrary m directions, |A| >>_T k (m/log(2n))^(1/a) when k>=L+1.

## Explicit and limiting exponents

Katz–Tao (https://arxiv.org/abs/math/9906097) show that if four projections x,y,x+y,x+2y of a graph of pairs have size at most N, its difference projection has size O(N^(7/4)). Taking x=z, y=z+6d yields T={0,3,4,6}, as in PatternThinning.md. Therefore for k>=7,

    K_k(n) >> k n^(4/7).

For arbitrary direction subsets the corresponding bound is |A| >> k (m/log(2n))^(4/7). For k=ceil(n^eta), full directions now give exponent 4/7+eta rather than 4/7+(23/28)eta, with no subpower divisor loss. The new explicit bound exceeds the earlier incidence exponent min(1/2+3eta/2,2/3+eta) for 0<eta<1/7. Combining (1) with any fixed rational projection theorem of exponent a works identically. Using the Katz–Tao limiting exponent gamma=1.6751308... (see https://arxiv.org/abs/2511.15135 for the reported bound), for each fixed delta>0 one obtains K_k(n) >>_delta k n^(1/(gamma+delta)) for k exceeding the diameter of the fixed index pattern. The constant and required length depend on delta. This dominates the previous incidence exponent for 0<eta<2/(gamma+delta)-1 when gamma+delta<2. No new sums-differences theorem is claimed.

## Modular and Hall use

For q>nk, represent A modulo q in [0,q), adjoining its translate by q. This integer set has at most 2|A| sites, and every chosen k-term progression lifts to it; (1) applies with only a further factor 2. This is a permitted modulus choice, not a claim for all small moduli.

If a Hall-deficient union of m rows occurs in H=kn slots, every row has at least k consecutive hits. With T={0,3,4,6}, inequality (1) on a densest dyadic band and |A|<m imply

    k << m^(3/7) (log(2n))^(4/7).

The same reasoning for arbitrary fixed rational projection exponent a gives k <<_T m^(1-1/a)(log(2n))^(1/a). This excludes small deficient families and improves the previous pattern-thinning obstruction in the long-row regime. For an nkb-slot deficient window one can either use k*b directly or select the sparse kn block to deduce kb <<_T m^(1-1/a)(log(2n))^(1/a). The integer-power budget for arbitrarily small exponents is still not reached; the known general matching exponent is not improved. No historical novelty is claimed for the localization argument.

## Finite arithmetic replay

The following executed deterministic check covers s=1..4, L=1..4, all nonempty subsets of [s,2s], k=L+1..3(L+1)+2, nine start formulas, and pattern {0,floor(L/2),L} with duplicate indices removed. It checks copy containment, per-row anchor multiplicity, presence of a witness in each two-block window, both summed inequalities, and the integer form of (1) for the elementary a=2,C=1 two-position pattern capacity. It is only a sanity audit, not a proof of the Katz–Tao theorem or a kernel verdict.

```json
{
  "configs": 20160,
  "copies": 91008,
  "blockChecks": 57708,
  "integerBoundChecks": 20160,
  "failures": 0
}
```
