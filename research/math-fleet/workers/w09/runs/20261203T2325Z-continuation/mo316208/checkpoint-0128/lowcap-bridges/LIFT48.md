# An explicit 48-label extension for any compatible high cap

Fix a lower phase t, a high phase C, and n=t+C+8m. Use absolute vertex v=t+z. The middle edge set Eₘ consists of (a+8j,b+8j) in relative z-coordinates, over (a,b) in P and 0≤j≤m. The result here applies to m≥2. A lower cap fills degrees absent on the j≥0 half-line. An upper cap fills degrees absent on the j≤m half-line, together with the seven designated small bridge ends. Assume a particular choice of these caps and middle edges already gives a Hamiltonian path on 1,…,n. The following construction produces the path on 1,…,n+48 with the same lower cap, the same high cap at n+48, and middle packets 0,…,m+6.

## The eleven words

Order each infinite strand toward increasing spatial level. This order agrees with the graph direction on the up strands and reverses it on the down strands. On each strand the spatial seam x,y is the first edge after the last edge with packet index j<0. The word W lists the segment from y inclusive to y+48 exclusive, in spatial order. Add t to each table value to get its absolute label. Local excursions can go backward in numerical value even in spatial order.

| Strand | x | y | W |
| --- | ---: | ---: | --- |
| down0.0 | 0 | 30 | 30, 12, 18, 24, 54, 36, 42, 48 |
| down0.1 | 2 | 8 | 8, 38, 20, 26, 32, 62, 44, 50 |
| down0.2 | −8 | 22 | 22, 4, 10, 16, 46, 28, 34, 40 |
| down1.0 | −3 | 17 | 17, 13, 33, 29, 49, 45 |
| down1.1 | 9 | 5 | 5, 25, 21, 41, 37, 57 |
| up3.0 | 3 | 39 | 39, 51 |
| up3.1 | −1 | 11 | 11, 47 |
| up3.2 | 7 | 19 | 19, 55 |
| up3.3 | 15 | 27 | 27, 63 |
| up3.4 | −13 | 23 | 23, 35 |
| up3.5 | −5 | 31 | 31, 43 |

On a down0 strand the extension adds two four-edge residue tours. On a down1 strand it adds three two-edge tours. On an up3 strand it adds one two-edge tour. The 11 strand words therefore contain 3·8+2·6+6·2=48 entries altogether.

## Relabel and subdivide

The 48 entries comprise exactly one integer in each residue class modulo 48. Write w(z) for the unique entry congruent to z modulo 48 and define

```
φ(z) = z       if z < w(z)
φ(z) = z + 48  if z ≥ w(z).
```

Map each old vertex v to t+φ(v−t). On each residue class, this is an increasing injection that skips exactly the entry t+w. All 48 skipped values are in 1,…,n+48 because 4≤w≤63, t≥30, C≥24, and m≥2. The residue-wise injection thus maps 1,…,n bijectively onto the enlarged interval minus these 48 entries. The lower endpoint of a residue class stays correctly within the interval even when t+w is its smallest positive element.

Within the relabeled list, insert W between x and y+48 on an up strand. On a down strand insert reverse(W) between y+48 and x. The original directed seam is x→y on up strands and y→x on down strands. Each of the 11 old seams is in the first three packets. Every skipped value is inserted exactly once, so the new list is a permutation. Every nonseam adjacent pair becomes φ(v)→φ(v′), in relative coordinates. Each seam pair expands to the directed adjacent pairs of the displayed word with its two outer endpoints attached.

## Finite identities proving the lift for all lengths

The following three exact finite identities suffice for later formalization.

1. For all eight packet pairs and each j=−6,…,−1, both endpoints z of packet j satisfy z<w(z). The same holds for every j<0, since j↦j−6 subtracts 48 without changing w(z). Every lower cap vertex is incident to an edge missing from the lower half-line, hence has such an index in the full doubly infinite packet. Its absolute label is fixed. The seven specified low bridge ends are fixed as well, because their labels are ≤14 and every t+w is ≥34.
2. For all eight pairs and j=3,…,8, both endpoints satisfy z≥w(z). Therefore every packet j≥3 is translated exactly to packet j+6. At every ordinary endpoint of a high cap arc the prescribed missing slot comes from j>m, so that vertex moves by 48. An upper arc between high vertices translates at both ends, and an upper long bridge translates only at its high end. The global high source and sink translate as well.
3. Expand the 24 directed edges of packets j=0,1,2 by the 11 indicated replacements and φ on each remaining pair. The 72 resulting directed edges are mutually distinct and are precisely packets j=0,…,8. These are equal finite sets, exhaustively checked as integer pairs.

Combining 2 and 3 gives, for every m≥2, the exact identity
```
stretch(Eₘ) = Eₘ₊₆.
```
Indeed the packets j=3,…,m contribute exactly the packets j=9,…,m+6. The caps transform as in 1 and 2. For a given finite base Hamiltonian path, no connectivity argument is needed in subsequent steps, since each step inserts explicit subwords into a single list.

For k steps, relabel an old vertex above its residue threshold by +48k and leave vertices below it fixed. Replace an up seam's interval by W, W+48,…,W+48(k−1), followed by its moved endpoint. On a down seam use the reversal of that concatenation. The original seam edge survives at the lower end of each expanded segment. This is also an explicit arithmetic-block formula for every path in a fixed n modulo 48 class.

## Rational objective and finite conditions

Let L be the rational sum for the lower cap, H(n) the high cap's expression including its seven bridges, and Bⱼ the sum for the j-th complete packet translated by t. Then the difference of the two full path sums is
```
S(n+48) − S(n) = H(n+48) − H(n) + Bₘ₊₁ + ⋯ + Bₘ₊₆.
```
Each packet sum vanishes by cancellation within equal endpoint sums. A symbolic high certificate gives H(n+48)=H(n)=0 whenever the high and bridge vertices are valid and distinct. The same lower cap supplies L in both paths. Therefore induction preserves a zero sum.

For an eventual high certificate, choose one compatible lower cap separately for each n modulo 48. Check a concrete Hamiltonian base on each of 48 consecutive n with m≥2. These 48 checks and the finite identities above suffice for all larger n, since the width-48 induction repeatedly subdivides the same 11 seams. A candidate window starts at n=C+46 for t=30,…,37, giving the six m=2,…,7 spins. The previous alignment proof supplies a wider-window choice starting at C+54 with m=3,…,8. A theorem covering all n≥8 would also require the finite prefix and the actual high cap.

Run `python lift48.py` for all three integer identities and 896 additional word-level tests. The tests provisionally complete each of the 128 actual lower forests to a Hamiltonian word at seven lengths with their seven designated bridge ends, then compare the entire lifted list with the predicted edge set, endpoints and vertex interval. These provisional upper arcs test incidence and subdivision. Their costs are unrestricted. The script also checks 336 added-packet rational identities with exact fractions.
