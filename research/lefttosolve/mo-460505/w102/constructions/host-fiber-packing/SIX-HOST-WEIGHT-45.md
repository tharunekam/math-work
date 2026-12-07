# Five-dimensional host packing and the six-host weighted section obstruction

Scope: the regular F3^7 translation model (v,k,m)=(2187,3,27), with 112 short cap directions S and 109 three-dimensional vector hosts. Every host has exactly four shorts, the other nine directions are nonshort and belong to exactly one host; two distinct hosts meet in vector dimension at most one. The short weight w(s)=(d(s)-1)/3 is integral, total 108. Inputs are ../CAP-SECTIONS.md, ../EXTENSION-112.md and ../WEIGHTED-CAP-SECTIONS.md. No linear symmetry assumption, no signed sample interval reassigned. This does not prove the registered root.

**Theorems.** (1) Every five-dimensional vector subspace contains at most six hosts. Equivalently at most five other hosts meet a fixed host and project onto a given quotient line. (2) If exactly six hosts are contained in a five-space U, then its section weight W(U) is at most 45 (previous integer incidence relaxation gives 47).

## Four-fiber cap bound

Fix a contained host H, normalize its quadrangle to e1,e2,e3,e1+e2+e3. The four directions of U/H give four affine fibers AG(3,3). The local short sets have no difference in the quadrangle directions and no affine triple. By exhaustive affine-cap generation their counts by size 0 through 6 are 1,27,243,864,1080,162,27, with no larger sets. Take the two largest fibers as the first two quotient basis directions. A change of splitting independently translates these two subsets, so take canonical representatives. To reach 16 or more exterior shorts, both largest sizes must be at least 4 (otherwise the total is at most 6+3+3+3). At sizes 4,5,6 there are 40,6,1 translation representatives. The other two fiber sizes are at most the second largest.

For first two sets A,B at quotient x,y, the remaining sets C,D at x+y,x-y must satisfy C disjoint from A+B; D disjoint from A-B, B+C and -(A+C). These are all cross-fiber collinearity constraints; local caps account for triples in one fiber or involving H. The Python sumset and independent physical projective JavaScript enumerations agree: 1923 normalized first pairs, 39709272 residual pair tests, 26590 survivors, all exactly size 16. Sorted size profiles and counts are (4,4,4,4):20286; (5,4,4,3):3840; (5,5,4,2):960; (6,4,3,3):320; (6,4,4,2):960; (6,5,4,1):192; (6,6,4,0):32. Thus a five-space containing a host has at most 20 shorts, including at most 16 outside that host. The physical verifier from the preceding local archive is now published at commit 78c438728122b1b2b18a7475a6c6aa4c4295bca8, blob 729d14937135cadc361a272d65d53ebd39a8490d, matching the executed archive bytes.

## Group bound

Group the other hosts inside U by their point of intersection with H, necessarily a short. Same-group exterior point sets are disjoint. Hosts of different groups necessarily meet in exactly one exterior short (dimension 3+3-5>=1). If only one group occurs, each host uses three distinct exterior shorts; hence at most five. If at least two groups occur, each has at most three members; the previously proved NO-TWO-TRIPLE-HOST-GROUPS.md at 7bd8d4bf282313db4f9c264e5ab01aa206c37de3 excludes two groups of size three.

Normalize a chosen group of size at least two to direction e1. With U=H+T and dim T=2, its hosts are graphs of two-by-two matrices from T to H/e1, with free coordinate along e1. A change of splitting makes the first graph zero. The difference of the first two matrices is invertible (same-group exterior disjointness); change quotient basis to make the second the identity. If a third host is present there are precisely 27 graphs M with M and M-I invertible. For each other group enumerate all 81 graphs using a complement to its direction in H. Each graph has twelve exterior projective points.

The published physical replay enumerates every admissible selection of the remaining three groups, with at most two in each. It enforces required pair-intersection sizes, the cap of forced shorts and at most three exterior shorts in each host. In the triple branch each new host meets all three initial hosts at distinct points, exhausting its short budget; hence every later intersection with another new host must be among those three. These are necessary monotone tests. The maximum number of other-group hosts is three in each branch, with equality only at profile (1,1,1). There are 90 double branches and 108 triple branches. In each of the 108 triple branches the six selected exterior hosts have forced short counts (1,3,3,3,3,3). Every unused point of the deficient host either conflicts with the cap or lies in an already saturated host. Thus none can add even one of its two missing shorts. There are at most five other hosts. If every group has size at most one there are at most four, completing (1).

## Stronger weight bound at six hosts

Let a=6, b, c count all hosts meeting U in dimensions 3,2,1 respectively; no intersection can be zero by dimension. Thus b+c=103. Let n=|S intersect PG(U)|, W be its weight, and y count the b crossing projective lines having two shorts. Counting incidence gives
    121+3W=13a+4b+c=181+3b, so W=b+20.
The six contained hosts use 54 distinct nonshort points; each crossing line has at least two nonshort points which cannot be used by the contained hosts or any other crossing line. Therefore
    2b<=67-n.
The short incidences satisfy
    n+3W<=24+2y+(b-y)+c=127+y,
so y>=n+3b-67.

Suppose W>=46. Then b>=26, n<=15 and y>=n+11. We reduce the six contained hosts to a normalized double branch. If all six meet at one short, their distinct remaining triples of shorts give n>=19, impossible. Otherwise no five can share a short: an outside host would need five distinct intersection points, all short. If four share a short, choose one of the two outside hosts as H. It meets those four in four distinct shorts, and the other outside host must meet it at one of those four. Its group profile is (2,1,1,1). If no four share a short, every host has at most two other hosts in a group; because it meets five others, some group has two. The double enumeration excludes profile (2,2,1), leaving (2,1,1,1). Thus every six-host section with n<=15 is covered by the 90 double branches.

For each branch enumerate every cap containing all forced points and exactly three exterior shorts on each of the five graph hosts. To do this, pick a deficient host and branch on all possible new short points in that host. Reject points forbidden by a prior pair or by a saturated host. A memo key is the set of chosen shorts, which determines all remaining restrictions. On satisfying every host, enumerate extra cap points outside the union of the six host subspaces in increasing point order up to n=15. This covers every admissible cap: extra points outside the hosts can be added last, since the constraints are monotone. No arbitrary truncation occurs within this size range.

For each cap, construct the free secant graph: vertices are nonshort points outside all six host subspaces, and an edge consists of the two nonshort points of a line through a pair of cap points, when both nonshort points are free. Each crossing line counted by y needs such an edge, and distinct crossing hosts have disjoint nonshort points. Hence y is at most the matching number, itself at most min(number of eligible edges, floor(number of incident vertices/2)).

Two independently generated enumerations agree on 90 double branches, 1638 exact host-cap completions, and 590238 sections up to size 15, with the following complete counts and maximum elementary matching upper bounds:
    n   sections    upper bound on y
    11       18       1
    12      648       5
    13    10692      11
    14    97524      14
    15   481356      17
There are no smaller caps in this domain. Every upper bound is strictly below n+11. This contradicts W>=46 and establishes W<=45.

## Reproduction and limitations

- JavaScript actual projective-point replay with direct graph host generation, reversible forbidden-point counts and first-deficient-host branching: verify-six-host-weight.js at 2a626d7b94f0acf42c3428672ff768bc6cac85bf, blob 3b3344a641a008d4678d5af424a981c4edc5cf8d. It executed successfully in the JS runtime and asserts all stated census totals, all 108 shortages and both maximal branch profiles.
- Python independent coordinate/bitmask generation, Cartesian product of other-group graphs, minimum-slack deficient host branching, bitmask free-secant endpoint count: six-host-section-fast.py at 1dd7c0731cbb9dc40238198d0f2cf699878527bf, blob d342b96c6543269b2ab5d9c42f562f2104616447, SHA256 b0fad744353e356f2f709b1fbedb0fc55223a03f411ef566cfc994e8105fce04. It executed locally with exit zero, 4698 distinct fill nodes and the same full section/upper-bound histogram as the JS replay. Both source commits were read back byte-for-byte.
- An additional Python exact maximum-matching replay for n<=13 returned maxima 1,5,9. The larger initial NetworkX matching run for n<=15 timed out; the elementary upper bound is independently verified and sufficient, so no unfinished exact matching claim is used.
- The earlier local archive checksums all matched. The four-fiber Python and some original redundant group sources remain in that archive, not all separately published here. No Lean acceptance or full geometry is asserted. The bound does not exclude a six-host section with smaller weight or any unrestricted existence case.

This checkpoint is outside the live signed constructive intervals. Current central generation 15 was observed expired at 2026-12-07T00:23:09.576027Z; official renewal run 47718706763 was queued on inspection. Constructive successor 47651743814 had two completed scientific waves and wave 3 queued. No competing lease write or reservation was made.
