# Five disjoint projected Steiner systems

These results concern a subclass of the local direction geometry for MO 460505. A direction design has 66 points and 143 blocks of size six, with each pair covered once. Five disjoint 13-point projections leave one point at infinity. Its 13 blocks meet each projection once. All other blocks have group intersection sizes 3,1,1,1,0. In the cyclic construction a rotation permutes the five projections and fixes the 13 infinite blocks individually.

## Two small obstruction arguments

For an involution of an STS(13), the fixed symbols form a subsystem. A proper fixed set has at most six symbols: each fixed symbol has a distinct third point on its line with any one moved symbol, and all those third points are also moved. The fixed count is odd. Five fixed symbols are impossible since a triple decomposition on five symbols would require 10/3 blocks. If exactly one symbol were fixed, the other six involution pairs exhaust the lines through it. Off those lines the ten orbits of triples each use three distinct two-point fibres. For each of the fifteen pairs of fibres the two possible binary-label differences must each occur once. But every individual binary triangle has either zero or two unequal edges. The total cannot be fifteen. Hence any nontrivial STS(13) involution fixes exactly three symbols.

The stabilizer of an unordered family of five disjoint projections has odd order. For an involution preserving this family, one, three or five projections are fixed. With exactly one fixed projection A, there is a fixed STS triple in A: if two symbols are interchanged, use their unique triple, or choose any triple if the action is trivial. The triple determines a fixed A-focused six-block. Its omitted projection would be a second fixed projection. With at least three fixed projections, apply the previous paragraph to one of them. At least three infinity fibres are fixed, each containing a fixed point from each fixed projection. Including infinity gives at least ten fixed points, exceeding the direction-design involution bound of eight. This last input uses the fixed-line incidence hypotheses documented in the W127 fixed-line census and no classification of STS(13).

A prime-order-three action fixing the five projections individually is also impossible. If it acts nontrivially on fibres, the fixed STS subsystem has size one: the count is one modulo three and at most six; four points cannot support an STS. As 26 is two modulo three, some triple of a fixed projection is invariant. Its focused six-block has three singleton points in three individually fixed projections, hence uses three fixed fibres. If it acts trivially on fibres and projections it fixes every point.

## Cyclic local inventory

Fix one infinity fibre i. It meets six focused triples and six singleton rows. For a nonzero colour d, count the twelve other fibres at difference d. A row containing i with label e and missing nonzero colour m has one copy of each nonmissing colour and two extra copies of zero. Its contribution is 1 + 2[e+d=0] - [e+d=m]. Thus the number of its twelve rows with m-e=d equals twice the number with e=-d. If singleton label e occurs four times, all six focal triples through the fibre miss colour -e. Five occurrences are impossible. The companion Python inventory inspects all 12,376 six-term multisets of the twelve allowed singleton (label,missing) types. Exactly 1,800 satisfy the four equations for some nonnegative six-term anchor histogram. All 84 anchor histograms occur. These are local necessary conditions.

## Hadamard quotient construction and finite census

Use Brendan McKay's machine-readable representatives of the 487 equivalence classes of Hadamard matrices of order 28. Number rows and bit positions starting at zero, with the least significant bit first. Given rows a,b and a column c, restrict to the 14 positions where their product agrees with its value in c. Multiply columns by row a and then normalize all remaining row signs on column c. Delete a,b,c. Orthogonality with the two removed rows shows each surviving row has six positive entries. Column orthogonality with c gives replication twelve. Pairwise column orthogonality gives pair multiplicity five. This yields a 2-(13,6,5) quotient on 26 six-subsets, counting multiplicity.

Source and format: https://users.cecs.anu.edu.au/~bdm/data/hadamard.html

Data: https://users.cecs.anu.edu.au/~bdm/data/hadamard/had28.txt

The tested selectors are a=0,b=1,c=0 for each of the 487 representatives. They yield 486 distinct *labelled* row multisets. All are simple. Some contain two rows sharing five symbols. A positive lift must then have five distinct coordinatewise differences on that overlap, adding one linear equation. Repeated rows would be impossible by the same argument.

Normalize each anchor triple to zero, with one F5 unknown for each of the 78 singleton positions. For each fibre pair, its five label differences sum to zero. For each pair of rows meeting in five fibres, their five coordinatewise differences also sum to zero. Compute a kernel basis. Any distinct-difference constraint identically zero on this kernel rules out the placement. Otherwise the program tests every projective point of the kernel; any successful finite design would be rechecked on all 2,145 pairs. The independent Lean lemma characterizes the four nonzero differences of a fibre pair by the first four power sums.

With the symbols in their given order there are four labelled STS(13)s invariant under translation modulo 13. Matching their triples to quotient rows gives 212 anchor assignments over the 487 catalogue selectors. The kernel vanishes in 191 assignments. In the remaining 21 assignments a repeated difference is forced.

Separately, each quotient's whole automorphism group is enumerated by permutations preserving triple multiplicities and certified against its complete row multiset. The order distribution is 478 trivial, one of order two, six of order three, one of order six and one of order twelve. Only selector 427 (one involution fixing three symbols) and selector 430 (one order-three action fixing one symbol) admit prime-order cycle types compatible with an STS(13). The former admits no invariant anchor placement. The latter admits 837. Their F5 linear equations have trivial kernel in 599 cases. A repeated difference is forced in 235. The other three fail on all 93 projective kernel points combined. The labels were unrestricted, even though these 837 anchor placements preserve symmetry. This census concerns only the chosen Hadamard selectors and the stated classes of anchor placements.

Reproduce in this directory:

    python -B quotients.py
    OPENBLAS_NUM_THREADS=1 python -B anchors.py
    python -B automorphisms.py
    OPENBLAS_NUM_THREADS=1 python -B symmetric_anchors.py
    python -B fibres.py

The two Lean files are standalone research lemmas. Their receipts state precisely the theorem, toolchain, source SHA-256 and axiom report checked. The ambient 133-point problem remains open.
