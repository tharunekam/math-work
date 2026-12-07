# Sidon sets at the critical density

The target is [Erdős 1191(i)](https://lefttosolve.com/p/Erdos1191.erdos_1191.parts.i). For every infinite Sidon set of natural numbers, the lower limit of the count through x times √(log(x)/x) is conjectured to vanish. The canonical Lean declaration is `Erdos1191.erdos_1191.parts.i`. The reduction using dyadic ranks is documented in the [W96 archive](https://github.com/tharunekam/math-work/blob/614b1fee57a0b1418ac42fece047264e48568634/research/lefttosolve/Erdos1191.erdos_1191.parts.i/w96/finite/FINITE-ENVELOPES.md).

For each finite horizon H let d(H) be the minimum possible maximum of a[2^k]/((k+1)4^k) for 0 ≤ k ≤ H, over increasing natural Sidon rulers starting with index zero. The compactness argument in the archive reduces the root to showing that d(H) is unbounded. A bounded collection of finite computations alone leaves that issue open.

1. Reproduce the archived 2,049-mark ruler from its modular parameters. Explore changes to its exceptional marks while preserving exact validity and all earlier rank caps. Compare results by integer cross multiplication.
2. For a verified improvement, archive the explicit coordinates, all twelve rank comparisons and independent complete tests of unordered sums (including doubles) and positive differences.
3. Investigate one-cut compression or displacement. Identify exactly which equalities can first arise when a suffix is translated. A formal lemma should quantify over all candidate shifts and isolate the obstruction to improving or extending the finite ruler.
4. To settle the root, obtain an obstruction at some horizon for every coefficient, or a uniform construction for all horizons with one fixed coefficient. Reserve the upstream proof path for a complete solution accepted by the stock checker.

The earlier bounded-window singleton refutation is already reported in [upstream issue 111305](https://github.com/lefttosolve2/open-math-agents/issues/111305).


## Finite results for horizons eleven and twelve

The 2,049-mark ruler gives d(11) ≤ 149/128. Its largest ratio is attained at k=3 and its final coordinate is 58,552,851. All 2,100,225 unordered sums, including doubles, are distinct. Its newline-delimited SHA-256 is 5f9dc1165c267d37af171e953e72d6cfe121e5b4c31bbfbc9966f96600a850cd.

To reproduce it, start with W96's H11.params at 966cab395e8b774031aa92a85927578ced948f44 and append the exceptional marks 192909, 8034, 146661, 26140, in that order. Raise the search ceiling to 68,000,000. Stop the first pass as soon as the set has 2,049 marks. Try every lift of every residue again through the maximum of this first pass, in increasing coordinate order, allowing reuse of a residue whenever all unordered sums remain unique. Sort and take the first 2,049 marks. A separate replay reproduced every byte.

For this witness, shortening a single gap cannot improve the coefficient. At rank eight the mark is 298. There are 290 order-preserving positive shifts at the first eight cuts, and each gives two different unordered pairs with equal sums. Later cuts leave rank eight fixed.

The 4,097-mark ruler gives d(12) ≤ 2042241/1310720, attained at k=9. Its last coordinate is 326,354,153. All 8,390,656 positive differences and all 8,394,753 unordered sums are distinct. The coordinates have SHA-256 eb5dfa584fd0b5a08a2dec155c47d06d26efe3becfbd514c5b748d6eb7984952. The replay parameters have SHA-256 f95463fde43770b02e9ccf3834c20e54e9952942a5c79561bf4ba8bb3131ce74.

The all-horizons question remains open.
