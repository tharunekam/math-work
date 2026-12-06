# Half-residue rulers for Erdős 39 through scale 115

There is a joint family of Sidon blocks satisfying the exact registered count and disjoint positive-difference conditions for every scale \(0\le j\le115\). Their combined cardinality is **53,105,028,821,841** and the last block has **14,888,571,372,696** points. The construction uses the previously checked blocks through scale 66 and one prime ruler thereafter. This is finite evidence for the open dyadic hypothesis. [Earlier bands](band-rulers.md) · [Registered target](https://lefttosolve.com/p/Erdos39.erdos_39.R2.H1.R1.H1)

## Difference uniqueness

Let \(p\) be an odd prime, \(h=(p-1)/2\), and \(r_i=i^2\bmod p\) for \(0\le i<p\). Put \(S_i=pi+r_i\). Partition indices according as \(r_i\) lies in \([0,h]\) or \([h+1,p-1]\). Use a single half for each block, and translate its first mark to the start of the desired dyadic interval. Different blocks can use different halves.

The full sequence \(S_i\) is increasing because its high digit increases by at least \(p\), while its remainder can fall by at most \(p-1\). A positive difference from indices \(i>j\) within one half is \(p(i-j)+(r_i-r_j)\), where \(|r_i-r_j|\le h\). An equal positive difference from another admissible pair \(u>v\) therefore satisfies

\[
p\big((i-j)-(u-v)\big)=(r_u-r_v)-(r_i-r_j),\qquad
\big|(r_u-r_v)-(r_i-r_j)\big|\le2h=p-1 .
\]

It follows that \(i-j=u-v\). Modulo \(p\), equality of the residue differences is \((i-j)(i+j)=(u-v)(u+v)\). Cancelling the common nonzero difference and then using the invertibility of 2 gives \(i=u,j=v\). Thus disjoint index subsets supply mutually disjoint positive differences and are individually Sidon. Every within-block positive difference is at least \(p-h=(p+1)/2\).

## Placing the blocks

Write \(k_j=\lceil2^{j/2}/(j+2)^2\rceil\). The seed and the first three previous bands, ending at \(j=66\), have maximum individual diameter \(W=25,488,864,554,212\). Take \(p=56,000,000,000,053\). Its minimum gap \((p+1)/2\) exceeds \(W\). The primality check uses a recursive Lucas certificate: 2 is a multiplicative-order witness and \(p-1=2^2 3^4\cdot1301\cdot132851273\). The accompanying checker verifies the witnesses and factors recursively.

For \(j=67\) take indices \(0,\ldots,k_{67}-1\); for \(j=68\) take \(p-k_{68},\ldots,p-1\). Here \(k_{67}=2,551,566\) and \(k_{68}=3,506,096\). Both runs lie in the low residue half, since \((k_{67}-1)^2\le h\) and \(k_{68}^2\le h\). Their spans are respectively \(p(k_{67}-1)+(k_{67}-1)^2\) and \(p(k_{68}-1)+1-k_{68}^2\). They fit their dyadic intervals.

For \(j=69,\ldots,91\), partition the index range into windows of at most

\[
D_j=\left\lfloor \frac{2^j-1-h}{p}\right\rfloor+1
\]

consecutive indices. Divide each window into its two residue halves. Any one cell has span at most \(p(D_j-1)+h<2^j\). If \(U\) indices have been used previously, then

\[
p-U>2\left\lceil p/D_j\right\rceil(k_j-1)
\]

guarantees a cell with at least \(k_j\) free indices. Choose that many indices within the cell. Across these 23 stages the smallest excess in the displayed strict inequality is 4,790,027,385,813 at \(j=69\). A deterministic choice is the first adequate cell in window/half order followed by the smallest free indices in it.

From \(j=92\) onward \(D_j\ge p\), so an arbitrary subset from one half fits. Since \(p\equiv1\bmod4\), \(-1\) is a square in \(\mathbb F_p\). Multiplication of indices by a square root of \(-1\) pairs the fibers over nonzero residues \(r\) and \(p-r\). The zero fiber is the singleton \(\{0\}\), giving exactly \(h+1\) low-half indices and \(h\) high-half indices. Only 20,765,161,969 indices were used through scale 91, leaving at least **27,979,234,838,057 in each half** regardless of the earlier choices.

| Half | Assigned scales, in descending order | Total indices |
|---|---|---:|
| Low | 115, 112, 110, 108, 106, 104, 103, 101, 99, 96, 95, 92 | 26,542,598,886,288 |
| High | 114, 113, 111, 109, 107, 105, 102, 100, 98, 97, 94, 93 | 26,541,657,910,057 |

Both totals fit even in the conservative capacity. Taking consecutive batches of unused indices in increasing order within each half completes all choices. Translating each chosen set of marks to begin at \(2^j\) preserves its positive differences and puts it inside \([2^j,2^{j+1})\).

## Limit for a common ruler starting at 67

Even with the best choice of prime, this single-ruler method starting at 67 cannot reach 116. A block of size \(k_{67}\) has index span at least \(k_{67}-1\). Within one half its mark span is at least \(p(k_{67}-1)-(p-1)/2\), forcing

\[
p\le\left\lfloor\frac{2^{68}-2}{2k_{67}-3}\right\rfloor
=57,836,653,782,287.
\]

Scales 67 through 116 would require 73,805,278,791,962 indices counted with multiplicity. Two blocks sharing two underlying indices would repeat their positive difference. Even allowing overlaps of one index per pair of blocks therefore requires at least \(73,805,278,791,962-\binom{50}{2}=73,805,278,790,737\) distinct indices. The upper bound on \(p\) makes this impossible. A different starting scale or a construction using more than this one ruler is outside that obstruction.

## Arithmetic checks

The companion half_ruler.py checks all window and bin inequalities, independently rechecks the prefix spans and all selected primes, and tests the gap argument on 34,378 within-half positive differences across 30 small odd primes. It also verifies the earlier uniform-window certificate for \(p=52,000,000,000,079\) through \(j=114\); its narrowest pigeonhole excess is 3,073,443,285,163 at the last scale. The large choices are justified by the integer capacity inequalities, without enumerating the trillions of indices. [Executable certificate](half_ruler.py)
