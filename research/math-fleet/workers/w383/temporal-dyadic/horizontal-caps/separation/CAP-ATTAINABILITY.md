# Extremal two-cap heights at arbitrary fixed times

Let M(h,e) be the largest attainable later cap height, allowing infinity, when the first cap height is exactly h and the elapsed time is d=h+e. Inputs may be finite. The earlier sharp finite stair table concerns e≤8,183. Two more conclusions apply without that restriction.

## Every fixed excess has an eventually periodic extremal law

Fix e≥1. Let s=ceil((2e−1)/5). The one-sided moving-prefix clock theorem from CAP-SEPARATION.md supplies a white bit between offsets K=5s and H=5s+8·2^s+6 by every sufficiently large age, for every one-sided initial row with a leftmost black. Take width m=H+2. For every q<2e this identifies a first zero at or beyond q and its subsequent bit within the prefix. Thus its right cap ceiling R(v,q), the leading length of ones plus the bit following the first zero, is determined by the finite m-bit word v.

The exact set of admissible first-row right-wave states A_m consists of all odd m-bit words obtained as follows. Choose (m+2) original bits, with the disjunction of the first two nonzero. Place them starting at r−1, in increasing spatial order, with all preceding sites near r black. Compute the m output bits starting at r by the genuine update and retain the words whose leading output bit is black. This description is both necessary and sufficient. Reversing a string of zero outputs from site r−1 to h gives x(i−1)=x(i) OR x(i+1); it forces the original bits through r−2 black when the initial cap core and fringe are black/nonzero as required. If the pair x(r−1),x(r) were both zero the same inverse would propagate zeros through the original fringe. Thus the admissible word set is independent of the physical r≥h. Taking the pre-r portion solid gives the converse.

For large h, let D=h+e−1. The exact extremal height is
$$
 M(h,e)=e+\max_{v\in G^D(A_m),\ 0\le q<2e} R(v,q),
$$
with the autonomous finite prefix map G from SHARP-ENVELOPE.md. The witnesses follow the same construction: put r=h+2e−1−q and choose a maximizing q at the left boundary of its run. If the best R is only 1, the choice q=0 is admissible and already attains at least 1. The true signal from −h on the first row forces the preceding site e−1 black at the target time; the remaining left sites are independently set in descending order. The complete computation for e≤8,183 has best R≥3, so the small exceptional case never arises there.

Every finite G-orbit eventually cycles. Its cycle period is a power of two, because appending one new moving column only preserves or doubles the previous temporal period. Thus the set G^D(A_m), and hence M(h,e), is eventually periodic in h for every fixed e; its eventual period divides the largest prefix period. The recurrence and the explicit finite bound give an algorithm for the entire eventual law. This result concerns the extremum across initial conditions.

## Unbounded later heights at fixed time

For fixed d>0 and exact first cap height h, arbitrarily large later cap heights are attainable if and only if there is a two-sided d-step predecessor of the all-black configuration with a rotation having exact cap h.

For necessity take a convergent subsequence of initial rows for which the cap at time d grows. Exact height h is a finite cylinder condition, so the limit keeps it. Every site at time d is black since the solid later cores cover all fixed positions eventually. Conversely, from such a precursor retain the finite cone needed for the first cap and the desired later height k. The height at time d is at least k. For sufficiently large k the far input site −k−1−d lies outside both the first cap's defining window and the cone of every site at time d from −k to k. Choose this bit to make the site −k−1 at time d white by leftmost permutivity. Then the later cap is exactly k. All other unprescribed sites may be white.

A full all-black d-step predecessor belongs to the strict extinction level d+1 of the earlier vacuum tree. Every such predecessor is periodic, by the four-state inverse. In a mixed cyclic row consider a black run of length l followed by g whites. At positions with the immediately preceding site within that run, possible cap heights take the values min(i,l−i+1[g=1]) for i=1,…,l. Together with height zero these include every integer through floor((l+1[g=1])/2). Hence for each time d the unbounded first heights form an initial integer interval. The endpoint is computed by one scan of each periodic inverse word.

The independent inverse traversal through d=19,999 inspected 313,331 nonconstant necklaces and agreed with the previous 313,332 nonwhite necklaces through extinction depth 20,000 after including the all-black word at d=0. A second implementation evolving all states on rings of sizes 6,9,12,15,16 checked the exact full height masks against the inverse algorithm up to age 64. Through d=999,999 the earliest ages with unbounded later heights are:

| First cap h | Earliest elapsed d |
|---|---:|
|1|2|
|2|4|
|3|8|
|4,5|42|
|6|67|
|7|372|
|8,9|500|
|10,11,12|6,933|
|13|23,805|
|14|44,275|
|15,16,17|136,244|

More generally, the first cap produces a white interval of length 2h−1 at age one. That row is a nonwhite ancestor of the vacuum at depth d, since it still reaches the all-black row at age d. Thus 2h−1≤G_d, where G_d is the earlier maximal white-gap statistic. The previous complete million-depth G_d≤33 already rules out unbounded later heights for h≥18 at any elapsed time up to one million. Compactness gives a finite bound whenever no such periodic ancestor exists. For an explicit crude bound, one can rewind the later black interval along the earlier preimage transport estimates until the interval of agreement contains the earlier cap's finite window.

The actual finite singleton always has finite caps. These time-dependent attainable spectra characterize a genuine obstruction to further bounding one cap solely from its predecessor height and age.

The complete inverse traversal through d=999,999 visited 36,570,199 nonconstant necklaces, representing 3,636,105,216 distinct phase words. Adding back the constant branches reproduces the earlier independent million-extinction-depth totals of 36,570,200 nonwhite necklaces and 3,636,105,218 configurations including the vacuum. The per-delay histogram counts the initial constant-black d=0 case as well. No earlier height above 17 has unbounded later caps in these elapsed times. Run `node check-million-extinction-caps.mjs 999999` to reproduce the JSON, including 1,100 progress checkpoints. This is an exhaustive finite enumeration with two independent shorter cross-checks. The equivalence connecting the spectrum to exact cap attainability is given above.
