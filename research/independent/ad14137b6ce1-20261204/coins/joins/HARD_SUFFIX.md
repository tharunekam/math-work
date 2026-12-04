# Universal suffix tests from extreme feasibility profiles

For a fixed budget m write F(x) for the upward-closed subset of the
integer square [0,m]^2 that pays x. Encode it by one bit for every
pair of capacities. A gap column between rows makes a left shift by
one add a negative term, and a shift by m+2 adds a positive term.
Let T(A,B) be the clipped union of the positive shift of A and the
negative shift of B. For A=F(x), B=F(x+1) this is F(2x+1).

Among a collection of profile tuples keep only the componentwise
inclusion-minimal ones. Every suppressed tuple contains a surviving
one, and both child maps are monotone. Hence this pruning continues
to give exactly the true inclusion-minimal tuples after arbitrarily
many further steps.

For the single suffix test, the tuples are (A,B). Their two children
are (A,T(A,B)) and (T(A,B),B). Project to the first component at
width t and again keep inclusion-minimal entries. A high prefix
frontier pays every positive-sign continuation by direct concatenation
if, for each surviving suffix profile, some affordable high-prefix
witness leaves capacities in that profile. Thus different high witnesses
may cover different suffixes. A separate complementary test can use
the frontier for the next high prefix, checking the endpoint explicitly.

For the joint test at width t set U=2^t and keep, for 0≤x<U,

    (A,B,C,D)=(F(x),F(x+1),F(U-x-1),F(U-x)).

The initial tuple is (F(0),F(1),F(0),F(1)). Put K=T(A,B), J=T(C,D).
Appending a low bit 0 or 1 gives (A,K,J,D) or (K,B,C,J). After the
desired width, project to (A,D) and again keep the inclusion-minimal
pairs. For a high prefix n, every such pair must have either its first
component covered by an affordable high witness for n, or its second
component covered with the sign capacities interchanged by a witness
for n+1. This certifies all words 2^t n+x in the subtree. It also
characterizes this condition exactly. Indeed a normalized signed
representation below the cut represents x or x-U, according to its
outgoing binary carry. The remaining high positions pay n or n+1.
Conversely the two concatenations are legal, even if unrestricted
suffix witnesses overlap high bits, since cancellation and carrying
cannot increase the sign counts. The y=0 endpoint is included in D.

The bit-test implementation associates one bit to each surviving
pair and precomputes the set covered by each residual rectangle.
OR these masks across high witnesses and require every bit. At m=29
up through t=120 the projected pairs fit eight 64-bit words.

The joint test yielded exact Bad(19,83)=9,010,841,141,729,977,155 and
Bad(29,119)=5,732,321,275,955,010,270,579. At m=29,l=120 the seven
million state cap stopped the method before completion. These unrestricted
integer counts also serve as independent controls for the disjoint-price
counter. To reproduce, run hard_suffix_tables.py with m,l,output, and
--joint. The baseline variant lacks --joint. Run terminal_hard_runner.py
with --build and an executable path, and --pack with the tuple table
and a binary lookup path. Set COIN_HARD_SUFFIX_TABLE to the binary path
when running the generated executable on the same arguments as
terminal_bad_words.cpp. Include the emitted source hash in the receipt.
