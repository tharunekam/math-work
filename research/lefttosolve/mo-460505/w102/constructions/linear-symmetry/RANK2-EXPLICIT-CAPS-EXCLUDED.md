# The three explicit rank-two caps cannot extend to a host partition

## Scope

This is a direct follow-up to ABELIAN9-COMMON-RANK2-NORMAL-FORMS.md (75f56b2660abac7897aec80406c6ee7edd0ffb6d). The three exact complete invariant 112-point caps constructed there are all excluded as candidates for the conditional regular ternary translation geometry. Other caps in the three parameter classes remain open. The argument actually needs only the mandatory host H, not the invariance of any other host under E.

## Exact covering condition

A vector host has 13 projective directions, exactly four of them short and nine nonshort. The nonshort sets of distinct hosts are disjoint and partition the 981 nonshort directions. The common fixed space H of the order-nine group is a mandatory vector host. In the encoding of the predecessor, H is the vector subspace with k=t=0, i.e. vector encodings from 0 to 26. Its nine nonshort directions are already occupied. Every nonshort direction r outside H must be contained in some different three-dimensional vector subspace P with exactly four short directions, and P cannot contain any of the nine nonshort directions in H.

Enumerate all pairs x,y of distinct short directions, form the projective direction set of span(r,x,y), discard spans of dimension below three, and retain only those with precisely four shorts. Deduplicate by the sorted 13-direction set. This domain is exhaustive: in every candidate host P, its four shorts span P because they form a quadrangle. With a fixed nonzero vector r in P, two of those shorts have independent images in P/<r>, and their span with r is P.

## Complete exclusions

Using the exact frozen cap recipes and encodings of the predecessor, the following nonshort directions outside H were found by an independent full host-orbit enumeration:
    (b,d)=(0,0): 265,343,777,858,993,1258
    (b,d)=(0,1): 265,343,759,840,993,1258
    (b,d)=(1,1): 309,360,760,781,999,1240
For each of the 18 listed directions, the exact pair-of-shorts enumeration gives 55 distinct candidate hosts. Every one of those 55 contains a nonshort direction of H, hence is forbidden. This is 990 checked candidate-host incidences with no survivors and no deferred cases. The contradiction does not require the remaining hosts to form invariant orbits.

An independently executed C++ implementation enumerates all triples of shorts first, retains the four-short 3-spaces, and then checks full host orbits against the mandatory H and disjointness of nonshorts. Its host totals for the three caps are 26710,26224,26116; the respective counts of orbits of sizes 1,3,9 are (1,32,2957), (1,32,2903), (1,32,2891). After discarding H and invalid orbits, the admissible counts for sizes 3,9 are (32,1928), (32,2052), (32,2039). Each case has the six uncovered orbit representatives listed above; exact-cover branching fails at the root.

Independent NumPy span enumeration and standard JavaScript signed-vector enumeration then verified all 18 uncovered representatives by the simpler mandatory-H collision test, without any assumption about the host orbit partition. The JS source rank2_uncovered_replay.js is at 4700ce4d3d23df9dfaa88ebf2b78fa701a737011 (blob 2c89a35006441a45bdfd7233cd79363059284dfd, exact text read-back). Run node rank2_uncovered_replay.js. Every record reports candidates=55 and mandatoryHostClashes=55. The Python and C++ source and full executed outputs are locally preserved. An initial C++ compile failed due to an ambiguous identifier norm; it was renamed nrm before successful execution. No results are attributed to the failed build.

This retires precisely the three constructed cap witnesses, not their parameter classes. It establishes a stronger cap/host necessary filter: for every nonshort exterior direction at least one four-short 3-space through it must avoid the nine nonshort directions of H. Future rank-two cap searches should impose this during cap selection. No signed placement ranges are affected. No full root proof, Lean kernel acceptance or upstream submission is claimed.
