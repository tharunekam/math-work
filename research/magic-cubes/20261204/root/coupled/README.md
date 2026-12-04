# A coupled all-height sieve for the original rank-7/9/10 row

Let r₇, r₉, r₁₀ be the ordered ratios of two roots in the three
sum-of-cubes representations. Given a rational row one can orient
the three pairs cyclically so that r₇r₉r₁₀=1. Swapping a pair is
negation in its elliptic group; the native eligibility conditions are
unchanged by this operation. The three ordinary groups have the exact
bases in w14_constructive/triad26, independently reviewed in
w14_triad_audit. This test is for the designated original-row surface,
not for every positive semi-magic square.

## Coupled images

On the curve y²=x³−432d² the ratio is (36d+y : 36d−y). At the origin
the pole of y makes the projective value (−1:1). At good primes the
numerator and denominator cannot simultaneously vanish at a finite
point. For projective pairs (A_i:B_i), the necessary relation is
ΠA_i=ΠB_i. A zero and an infinity in **different** factors make both
sides zero and are conservatively allowed; the existence of different
points in the same coset giving zero and infinity is not sufficient
by itself. These conventions preserve every rational solution under
specialization.

At 44 good primes ≤293, for m=2,3,5,7 the program computes the exact
reduction image G of each full rational group, H=mG, and the ratio set
of every coset of H. A global coefficient class supplies its label in
G/H. The triple of labels can be discarded exactly when no triple of
projective images obeys that homogeneous relation. Ten of the 176
tests exclude one or more whole coefficient classes. The implementation
checks 88 projective controls, including mixed zero/infinity cases.

## Counting dependent restrictions

For prime m each quotient is an elementary abelian m-group. The saved
addition table gives linear characters on the 26 rational-basis
coefficients. We never assume different reduction primes give independent
constraints at the same m. For each subset of failed tests stack their
linear maps. A tuple of forbidden outputs is reachable precisely when
it annihilates the computed left kernel. Count these by convolution
in that kernel and divide by m to the rank of the stacked map.
Inclusion–exclusion gives the joint passing fraction for that m; CRT
combines the four relatively prime coefficient moduli. The exact result
of these ten tests alone is 987426653359/46903347421875.

The earlier bad-prime conditions consist of nine disjoint product
cosets, each of index 864·18·42=653184. In each coset put v=a+Tz, with
the recorded affine shift and lattice basis transported into the
ordinary basis. Replace every matrix M by MT and each target y by
y−Ma. The procedure above then incorporates dependencies between old
and new constraints. In full coefficient space their joint density is
8070423223/42025399290000000.

At p=11 every reduction group is cyclic of order 12; the full
projective-ratio condition accepts exactly 166 of 1728 label triples.
In the nine native cosets it retains precisely 83/864 before the ten
good-prime filters. To intersect with the latter, split the label into
its parts mod 4 and mod 3. For an odd coefficient in a mod-4 label
form, the upper bit has uniform conditional density 1/2 after fixing
the parity. For an all-even form, divide by 2 if possible and test
the new parity; if all coefficients are zero mod 4 the shift alone
determines the label. Forms at this stage are supported on disjoint
axes. Inclusion–exclusion at 2 and 3 incorporates the exact resulting
linear conditions before combining with m=5,7. This avoids multiplying
overlapping tests. The final exact periodic density is

    319863371339 / 16137753327360000000

in all coefficient space, or 319863371339/222356610000000 within the
nine native cosets. This is about one coefficient class in 50.45 million
overall. It measures these necessary residue conditions; it is not the
probability of a rational row, an exhaustion of the infinite groups,
or a contradiction. Every native coset still has survivors.

## Rational reconstruction and search beyond the old bounds

In survivor.py a fixed random seed supplies 35,000 full coefficient
triples. Of these, 34,878 lie beyond at least two former native bounds;
41 pass all recorded conditions and all 41 fail the independent check
modulo a fresh prime. The saved positive control reconstructs three
actual positive sum pairs by exact arithmetic, as large as 18,090 bits.
They satisfy their individual cube-sum equations and all old masks, yet
fail the product relation modulo 307. Native and ordinary vectors and
signed-integer SHA-256 receipts permit exact reconstruction.

A separate exhaustive scan on 96 marked directions on each of the
rank-9 and rank-10 groups, taking odd multiples from 11 through 1023
and both necessary orientations, covers 4,737,927,168 combinations
strictly outside both old coefficient bounds, with the rank-7 axis
unrestricted. None survives. The separate positive control uses its
actual large third class and recovers two positive distinct rational
rows. See w14_constructive/triad26_after14; that control class is not
the target class.

To reproduce the coupled count, run triad_image.py 293, combine.py,
conditioned.py, eleven.py and survivor.py in that order. The independent
reduction recount and a second probability calculation are in
w14_coupled_audit. This package produces no nine-root witness or full
upstream theorem.

The auxiliary Lean module in the parent directory checks the homogeneous cycle law, period-12 invariance, failure of the three identity labels, and the 166/1728 label count. The count theorem is axiom-free. It is not the OMA solution.

The new seven-overlap classification suggests an independent constructive
test: after scaling a proposed common cube to 1, join two positive roots
x,y when x³+y³−1 is another positive cube. Four mutually adjacent
vertices with eleven distinct resulting values give three full squares.
eleven_cube_atlas.py uses every pivot normalization of 5,231 archived
taxicab identities and 5,325 pair-atlas presentations. The resulting
finite graph has 53,964 vertices and 28,504 distinct edges, including
14,252 edges crossing the unit value. It has no triangle, hence no
four-clique. This does not preclude triangles or four-cliques in the
full rational graph.
