# The unique longest interval and the longest recurrent interval of triangular outputs

Write T(j)=j(j+1)/2. Call an index j attainable if T(j) equals the integer formed by the absolute differences of consecutive decimal digits of some nonnegative integer. The decimal preimage can depend on j.

**Theorem.** Every interval of at least 52 consecutive attainable indices is contained in [787,843]. All 57 indices in that interval are attainable. There are infinitely many pairwise disjoint intervals of 51 consecutive attainable indices. In particular the longest run that occurs arbitrarily far out has length exactly 51.

## The upper bound

A word of differences describes a walk on the digits 0 through 9. For each starting state keep the set of possible last digits. A letter d updates that set using all moves of displacement +d or −d inside the digit interval. Allowing starting digit 0 leaves the answer unchanged since reflecting the digits through 9/2 preserves every step and turns a leading zero into 9. Prepending any number of zero differences leaves the initial set unchanged. Every suffix of an attainable word is attainable.

Set q=10^t. Whether the last t digits of T(j), including any padding, are attainable depends only on j modulo 2q. If j begins a run of length 52 then all 52 suffixes must pass. Testing all 200,000 initial classes for t=5 leaves 198. The ten possible lifts of each class give the successive layers through t=43. At t=42 the 312 remaining starts each have the form a·10^t+b; at t=43 there are 310 such labels. The two finite sets of rational pairs are in [the certificate](recurrent.json). Every positive a is at least 1/25, and every |b|≤844. For either parity the only labels with a=0 have b equal to 787, 788, 789, 790, 791 or 792.

For each label (a,b) and h=0,…,9, a lifted start is (a+2h)·10^t+b. Of the 6,220 transitions between the two parities, 622 give a label at the next parity by equality of coefficients. Each of the other 5,598 fails at a certified offset s<52 for *every* larger t of the same parity. The [modular digit-word argument](README.md) identifies the suffix at that offset as a fixed prefix, copies of one digit, and a fixed tail. The first checker verifies the affine residue and repeating-word identities. The independent checker verifies the quotient by three polynomial evaluations and recomputes the digit walk. In both checks the state before the tail is stable under two additional copies of the repeated digit, and the tail kills that state. Induction now covers every t≥42. This requires only containment in the listed labels, so a later failure of a retained label would also respect the upper bound.

For a fixed nonnegative start j, its representative modulo 2·10^t is j for sufficiently large t. A positive-slope label would make it at least 10^t/25−844. Therefore j is one of the six zero-slope labels. Each of those six starts actually works by the [57 explicit positive preimages](run-certificate.json). Both neighboring triangles, at 786 and 844, fail the digit-walk test. Longer runs contain a 52-term interval starting at each permissible interior position, so the displayed interval is the only maximal run of length at least 52.

## An infinite family of runs of length 51

For every even k≥4 set x=10^k and

    J(k)=(1000x²+500x)/3−11.

This is integral because x≡1 modulo 3. For each s=0,…,50, T(J(k)+s) is an attainable output. The first run starts at J(4)=33,334,999,989. These starts grow strictly, and the resulting intervals are disjoint. Because all starts exceed 843, neither endpoint can be extended to another attainable index.

Here is the arithmetic proof for all k≥24. For each offset the certificate contains a head followed by four pairs (d,S), where d is a single digit and S is a six-digit string retaining any initial zeros. The corresponding block consists of k−6 copies of d followed by S. Its value is d(x−10⁶)/9+val(S). Concatenating the four blocks after the head gives a polynomial of degree at most four in x. In each of the 51 rows its rational coefficients equal those of T((1000x²+500x)/3−11+s). For example s=0 has head `55555` and successive pairs `(5,611111)`, `(1,121499)`, `(9,998250)`, `(0,000055)`. The second checker proves the same identity using five distinct evaluations of these quartics.

Each row at k=24 admits a decimal digit walk. Extending any one edge of magnitude d from a to b to the three edges a→b→a→b inserts two copies of d without changing either endpoint. This preserves attainability as each repeated block is lengthened by any even number of digits. The verifiers also check the equivalent two-step stability of each reached state. Direct finite checks handle k=4,6,…,22. The [standalone Lean proof](RecurrentFamily.lean) independently proves that such 51-term walks exist beyond every starting bound. The [kernel receipt](RECURRENT_KERNEL.json) records the two accepted theorems, source hash and all axioms.

Run `python recurrent.py` to regenerate the JSON and `node verify.mjs --recurrent` to verify it independently. The default `node verify.mjs` still replays the original 57-term extremum. These results allow arbitrary integer preimages. The A087597 conjecture additionally requires triangular preimages.
