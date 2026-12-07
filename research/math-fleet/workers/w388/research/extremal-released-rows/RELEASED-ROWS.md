# What an extremal residue cover allows after a group of rows is released

Fix an integer cutoff x. Write H = Y(x), and choose classes covering the interval I = {1,…,H}. A row is one prime at most x. Both exterior sites 0 and E = H+1 survive. A hit on E extends the cover, and a hit on 0 extends it after translating every class by one. This argument holds for every maximizing choice of classes.

Release any m rows R and keep all other classes fixed. Let U consist of the sites of I missed by the fixed classes. Each of the m released rows has at least one originally private site. If it had none, its class could be reassigned to E. In particular |U| ≥ m. Write k = |U| − m.

## The exact savings on one augmented interval

For X a finite set of sites and R a set of m rows, a packing chooses distinct rows and pairwise disjoint groups of at least two sites in X. All sites in a group agree modulo its chosen row. Its saving is the sum, over its groups, of group size minus one. Let P(X,R) be its largest possible saving, with the empty packing allowed. Then

    P(U,R) = P(U ∪ {E},R) = P(U ∪ {0},R) = k.

For the lower bound, assign each n in U to one released row that covered it originally. Every row must occur, as witnessed by its private site. Take the groups of multiplicity at least two. Their saving is |U| − m. These groups also give packings on either augmented set.

For the upper bound, suppose a packing on U ∪ {E} saves at least k+1. Say that it uses g rows and covers c sites. The number |U|+1−c of remaining sites is then at most m−g. Assign them to distinct remaining rows and set each row to its site's residue. This covers I and E, a contradiction. The translated left extension gives the same argument for U ∪ {0}. The matching formulation is compatible with the earlier finite completion equivalence in W388's MultiPacking.lean. Here the equality uses the *extremality of the original interval*, the original row ownership, and an arbitrary subset of released primes.

If both exterior sites are inserted simultaneously, the saving is between k and k+1. A packing on U ∪ {0,E} of saving k+2 would cover the enlarged interval. Every packing with saving k+1 must use both exterior sites in non-singleton groups, since omitting either one would give saving k+1 on a one-sided augmentation.

## Distinct residues and the zero-surplus case

In the edge-colored graph on U ∪ {E}, put a q-colored edge between different sites agreeing modulo q in R. Any matching with distinct colors is a packing, so its size is at most k. Choose such a matching maximal under adding one edge. Delete its at most k colors and its at most 2k sites. For each remaining color, every pair of surviving sites has distinct residues. The same conclusion holds separately for the left exterior. A maximal matching for one exterior need not serve the other.

If k=0 all of U is injective modulo every q in R, and none of its residues is 0 or E modulo q. Thus for each such q

    m ≤ q − 2 + 1[q divides E].

In this case the saving with both exterior sites is exactly one if a released prime divides E, and zero otherwise. Indeed, the only possible pairwise collision is between the two exterior sites.

These statements place a restriction on a maximizing covering choice at every x. Turning that restriction into a quantitative asymptotic estimate still requires information about the solutions' actual sets U and R.

## Formal and numerical scope

ExtremalRepacking.lean proves the constructive grouped reassignment with distinct moduli, the bound for disjoint colored pairs and for general groups, and survival of both exterior sites. The modulus predicate is arbitrary, so it specializes to primes at most a cutoff x. Its mathematical hypothesis is the actual impossibility of covering [1,H+1]. The results concerning the maximum over packings and deleting a maximal matching are deductions above. The five named declarations passed stock Lean 4.33.1, with only propext and Quot.sound in their axiom closures. The source uses no Mathlib imports.

An exhaustive independent subset computation for the 22-prime 199-site witness found 8 zero-surplus released subsets, all subsets of {67,71,79}. Their private sites are respectively 140, 156 and 74. There are 80 one-surplus subsets. Across both one-sided augmentations of every such subset the largest colored edge count is two, and there is no pair of disjoint edges with distinct colors. The program enumerates all 4,194,304 subsets by the subset zeta transform and explicitly checks the indicated congruences. The input is the first maximizing residue tuple in the n=22 ancillary table of Mario Ziller and John F. Morack, arXiv:1611.03310v2, transported in W388’s exact 79 certificate. The sitewise upper verification for that value was merged in math-work PR 466.
