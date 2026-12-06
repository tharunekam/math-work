# Sidon sets at the critical density

The target is [Erdős 1191(i)](https://lefttosolve.com/p/Erdos1191.erdos_1191.parts.i). For every infinite Sidon set of natural numbers, the lower limit of the count through x times √(log(x)/x) is conjectured to vanish. The canonical Lean declaration is `Erdos1191.erdos_1191.parts.i`. The reduction using dyadic ranks is documented in the [W96 archive](https://github.com/tharunekam/math-work/blob/614b1fee57a0b1418ac42fece047264e48568634/research/lefttosolve/Erdos1191.erdos_1191.parts.i/w96/finite/FINITE-ENVELOPES.md).

For each finite horizon H let d(H) be the minimum possible maximum of a[2^k]/((k+1)4^k) for 0 ≤ k ≤ H, over increasing natural Sidon rulers starting with index zero. The compactness argument in the archive reduces the root to showing that d(H) is unbounded. A bounded collection of finite computations alone leaves that issue open.

1. Reproduce the archived 2,049-mark ruler from its modular parameters. Explore changes to its exceptional marks while preserving exact validity and all earlier rank caps. Compare results by integer cross multiplication.
2. For a verified improvement, archive the explicit coordinates, all twelve rank comparisons and independent complete tests of unordered sums (including doubles) and positive differences.
3. Investigate one-cut compression or displacement. Identify exactly which equalities can first arise when a suffix is translated. A formal lemma should quantify over all candidate shifts and isolate the obstruction to improving or extending the finite ruler.
4. To settle the root, obtain an obstruction at some horizon for every coefficient, or a uniform construction for all horizons with one fixed coefficient. Reserve the upstream proof path for a complete solution accepted by the stock checker.

The earlier bounded-window singleton refutation is already reported in [upstream issue 111305](https://github.com/lefttosolve2/open-math-agents/issues/111305).
