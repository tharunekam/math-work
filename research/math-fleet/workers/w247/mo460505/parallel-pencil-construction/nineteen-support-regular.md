# A regular six-point action needs at least twenty group supports

Consider a Steiner 2-(66,6,1) design whose eleven six-point groups form a parallel class and admit a common group of order six acting regularly on every group. **The transversal block orbits must use at least twenty different six-subsets of the eleven groups.** This applies to the cyclic and nonabelian groups of order six. The construction of an original 133-point geometry would require additional plane incidence.

The [preceding result](seventeen-support-global-interchange.md) excludes eighteen and fewer supports. Here the same conclusion applies more generally to any 44-row binary projection with a simultaneous interchange of all eleven pairs. Such an interchange reduces the problem to 22 complementary pairs of rows. Each group support has one or two row pairs. At nineteen distinct supports exactly three of the supports have two row pairs, and the other sixteen have one.

## The nineteen-support incidence tables

Each of the three doubled supports has multiplicity four among the 44 projected rows. It must meet every other support in three, by the [weighted outer-product identity](seventeen-support-classification.md). Fix two of the doubled supports. Their intersection, the two differences, and the outside region have sizes 3, 3, 3 and 2. If the third support takes $t$ members of the common region, its counts in these four regions must be $t,3-t,3-t,t$. Thus $t=0,1,2$ give the complete list of triples up to relabeling.

| Triple intersection $t$ | Further six-subsets meeting all three in three | Selections of sixteen passing all point and pair counts | Stabilizer of the initial triple | Isomorphism classes |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 2,592 | 0 |
| 1 | 32 | 76 | 48 | 6 |
| 2 | 32 | 76 | 96 | 5 |

The checker enumerates zero-or-one inclusion choices among the further six-subsets. After counting the doubled supports with coefficient two, each group occurs twelve times among the 22 base rows and each group pair six times. Whenever a count forces all its still-undecided entries in or out, the checker propagates that decision. It branches both ways on an undecided inclusion otherwise. To quotient the resulting complete tables, permute the three doubled supports in every way and permute the eleven points within the corresponding equal-incidence classes. Each isomorphism preserves the doubled supports, so this computes exactly the necessary orbits. Only two of the eleven resulting base designs are sums of two biplanes.

## Exhausting the sign choices

For each of the eleven possibilities, the [signed-column enumeration](seventeen-support-global-interchange.md) imposes exactly three disagreements on the six shared rows of each pair of group columns. Across any two base rows at most three agreements and three disagreements are allowed. Each of the eleven searches ends with zero eleven-column assignments. The complete base six-sets, counts at every depth and symmetry orders are in the [receipt](nineteen-support-regular.json).

Run the [checker](nineteen-support-regular.mjs) as `node nineteen-support-regular.mjs`. A final argument from 0 through 10 checks a single canonical table and gives the same incidence enumeration.
