# Reconstructing 66-direction designs from their exterior block fragments

This search attempts to construct additional Steiner $2$-$(66,6,1)$ designs by deleting a set $S$ of directions and refilling every block from the points outside $S$ that it contains. It allows the identities of the erased points in every affected block to vary together. Multiple complete tables do occur. In the families below, every completed table is isomorphic to its input. The target 133-point incidence space therefore receives no additional local model from these particular refills.

## All six anchor pencils and three arbitrary directions

Fix a six-point block. Apart from that block there are 72 blocks through its six points, and erasing the anchor leaves 72 fragments of size five on the sixty remaining points. A candidate pencil at one erased point is a partition of the sixty points by twelve fragments. A complete assignment is a partition of all 72 fragments into six such pencils. This deals with all six colors simultaneously and includes switches using any smaller subset of the anchor.

| Design | Anchors with six candidate pencils | Anchors with eight candidate pencils | Resolutions per anchor |
| --- | ---: | ---: | ---: |
| Each of Zagreb 1, 2, 3 | 143 | 0 | 1 |
| Each of BHR, the alternating-group design, and the Klein-four design | 128 | 15 | 1 |

For an arbitrary noncollinear triple of erased points, three distinct blocks retain four exterior points each. Assign the three missing pairs to these blocks up to permuting the erased points. This normalization covers every choice, since every permutation of the three pairs comes from a point permutation. Each of the 33 other affected blocks lost one point. At each of twelve exterior points on the missing-pair blocks, the label of its singleton fragment is forced, and all other exterior points require three distinct labels. Propagating the forced labels reconstructs the full input without branching for every one of the 42,900 noncollinear triples in each of the six designs. The collinear triples were already included in the six-color anchor calculation.

## An exact completion test for an arbitrary erased set

The blocks through an erased point partition the exterior points. Enumerate every exact cover of the exterior by nonempty fragments, allowing enough completely erased blocks to bring the pencil length to thirteen. Enumerate assignments of $|S|$ distinct candidate pencils to the missing points, enforcing the known erased-point capacity of each nonempty fragment. Two pencils may meet on at most one such block. Pencils of length thirteen already have to meet all other pencils. In the cases below every pencil has at least two nonempty fragments, so two missing points cannot use identical candidates.

The remaining pairs of erased points must lie on the completely erased six-point blocks. In the graph of missing pairs enumerate all six-cliques, then all partitions of its edges into such cliques. This recovers each physical block set up to permutation of the erased point names and of entirely empty fragment rows. The last verification checks all 2,145 physical pairs exactly once. A unique completion recovers the original. Where several completions survive, a second program compares the full point-block incidence graphs and checks the final point permutation on all 143 blocks.

## Holes defined by even intersection with every block

The block incidence matrix gives a binary dual code. A word of weight $w$ selects $w$ points meeting every block in an even number of points. The BHR and two W247 designs have the following exact completion counts. The three Zagreb designs have minimum nonzero dual weight 26; the weight-26 experiment in this table concerns the other three designs.

| Starting design | Weight 16 | Weight 18 | Weight 24 | Weight 26 |
| --- | --- | --- | --- | --- |
| BHR | 15 supports, one filling each | 5 supports, four fillings each | 580 supports, one filling each | 60 supports, six fillings each |
| Alternating group | 15 supports, one filling each | 5 supports, four fillings each | 580 supports, one filling each | 2,880 supports with one filling and 60 with six |
| Klein four | 15 supports, one filling each | 5 supports, four fillings each | 388 supports, one filling each | 1,024 supports with one filling and 60 with six |

A weight-16 support has four four-secants which partition it and 96 two-secants. This follows by counting the fifteen other support points on the thirteen blocks through each point: the excess over one per block is two. Exactly one of these blocks is a four-secant; none is a six-secant. Given one four-secant, a point on it must use twelve of the 96 surviving four-point fragments to partition the 48 exterior points outside its own two-point fragment. Even without preassigning those four-point fragments to any group, exactly the four original point pencils meet the condition in every case.

Each weight-18 support here is the union of three disjoint six-blocks, together with 108 two-secants in its block intersection data. Its 48 exterior points can be covered by twelve disjoint four-point fragments in 77 to 113 ways, depending on the design and support. The six candidate pencils assigned to one completely erased block must be mutually disjoint in their nonempty rows. Candidates assigned to different erased blocks must meet exactly once. There are exactly twelve compatible pairs of six-pencil groups and four complete triples in all fifteen cases. These give the four fillings in the table.

For weight 24 the numbers of orbits of supports under the supplied groups of orders 20, 12 and four are 44, 94 and 172, respectively. For weight 26 they are 12, 260 and 316. Every point permutation used for orbit reduction acts on the given block table. The exact cover enumerations and the final isomorphism tests are independent of any assumed symmetry of the output.

## Unions of two different weight-18 supports

In each of the three designs, the five weight-18 supports have a common six-point intersection and disjoint twelve-point remainders. Erasing the union of any two removes thirty directions. Its nonempty fragments come from eight unaffected six-blocks, 57 four-point fragments, 48 three-point fragments and 24 two-point fragments. Six blocks are erased completely. Every one of the thirty resulting experiments admits exactly seven complete fillings up to renaming the erased points and empty blocks. Literal point permutations take each of all 210 tables onto the appropriate original design.

## Data and replay

Run `node reconstruct.mjs all` in this directory, or select `anchors`, `small`, `24`, `26` or `30`. A second argument selects a single design, for example `node reconstruct.mjs 30 A4`. The [reproducer](reconstruct.mjs) and [summary](counts.json) preserve the normalization conventions and the support counts. The [historical bases](historical-bases.json) reconstruct the Krčadinac tables and Banakh–Hetman–Ravsky Example 3.1. The latter uses its published $\mathbb Z_{10}\times\mathbb Z_2$ action. The two remaining inputs are the [two W247 block tables](../new-direction-designs/README.md). The [earlier comparison and binary enumerators](../disjoint-plane-midpoint-flags/known-66-designs/) motivated the word choices.

The three order-13 designs are credited to [Vedran Krčadinac's catalogue](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html), including Denniston's original example. The fourth historical design is [Banakh, Hetman and Ravsky, Example 3.1](https://arxiv.org/html/2507.16009v5#S3.Ex1).
