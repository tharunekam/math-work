# Singleton rim incidences and an improved original nonunit matching

Written mathematics, 2026-12-09 UTC. w57, generation 2. Not Lean verified or independently reviewed. Inputs: SINGLETON-FAN-MATCHING.md and FIVE-SITE-COMPONENT-SLACK.md. All sites below belong to the ORIGINAL configuration.

Let A be a finite one-separated planar set without an exact unit equilateral triangle. At 0 < delta <= 1/20, write G for the straight-line short-edge graph (threshold 1+delta), H for its strictly nonunit subgraph, n=|A|, f for the bounded triangular faces of G, B for the number of sites not incident to six such faces, and d=3n-|E(G)|. The previous notes establish degree(G)<=6, f>=2n-2d+4, B<=6d, and the full-fan spoke/rim condition. A good site has six distinct cyclic neighbors, with all six successive pairs completing actual bounded triangular faces. Every triangular face has a nonunit edge.

## 1. A new bound for singleton components (independent of Tutte--Berge)

For ANY X subset A, let I be the set of singleton components of H-X, i=|I|, x=|X|, S=|E_G(X,I)|, and eII=|E(G[I])|. Let B_I and B_X count bad sites of I and X respectively. Then

    i <= 3x + 3 B_X + 4 B_I <= 3x+4B.                (1)

In fact, every triangle of G containing two vertices in I has its third vertex in X. Otherwise all three edges are incident to a singleton of H-X and join vertices outside X, hence are exact unit; this contradicts triangle-freeness. This applies to all triangular faces, irrespective of the status of their vertices.

At a good z in I, let r be its number of short X neighbors, and j its number of short I neighbors. The nonunit spoke condition gives r>=1. Whenever a rim position is occupied by an I-neighbor, both adjacent rim positions are X-neighbors: the two full-fan triangular faces incident to the edge joining the two I vertices must have a third vertex in X. Hence:
- r=1 forces j=0 (the two rim positions are distinct);
- r=2 gives j<=1 (two marked positions of a six-cycle have at most one common cyclic neighbor);
- r=3 gives j<=3 by the remaining number of positions;
- r>=4 gives j<=6-r<=2.

Thus j <= (3/2)(r-1) for every good singleton. Bad singletons contribute at most six each. Summing and using the nonnegativity of X degrees at bad singletons,

    2eII <= (3/2)(S-i+B_I)+6B_I
          = (3/2)S-(3/2)i+(15/2)B_I.              (2)

On the other hand, at a good vertex of X with k rim positions occupied by I, at least 2k-6 of the six consecutive rim pairs have both endpoints in I: at most 2(6-k) pairs have a non-I endpoint. Each such pair gives a distinct face of type XII at that X vertex, and that face is counted at exactly one X vertex. Since each I-I edge supports at most two bounded triangular faces, and each bad X vertex has short degree at most six,

    2eII >= number of XII faces counted at good X vertices
          >= 2(S-6B_X)-6(x-B_X)
           = 2S-6x-6B_X.                          (3)

Compare (2) and (3):

    S/2 + 3i/2 <= 6x + 6B_X + 15B_I/2.

Every good singleton has an H-neighbor in X by the spoke condition, so S>=i-B_I. Substitution gives (1). This improves the previous singleton capacity bound i<=5x+B in the dense regime. No assumption of maximal matching, connectedness, replacement sites, or global optimality is needed here.

## 2. Improved matching using the seven-site component slack

Choose X attaining the Tutte--Berge formula for H. Let v=n-x-i, c count the odd nonsingleton components of H-X, c3 and c5 count components of sizes three and five, and ce count even components. Put nu=nu(H), T=6nu-f. Use the existing proof of FIVE-SITE-COMPONENT-SLACK.md, which gives

    T >= x-B+2c3+2c5+3ce,
    7c <= v+4c3+2c5-2ce,
    nu = x+(v-c)/2.

The new (1) gives v>=n-4x-4B. Therefore

    7nu >= 7x+3v-2c3-c5+ce
         >= 3n-5x-12B-2c3-c5+ce
         >= 3n-5T-17B+8c3+9c5+16ce.

After substituting T=6nu-f,

    37nu >= 3n+5f-17B+8c3+9c5+16ce
          >= 13n-112d+20.                         (4)

The last line drops nonnegative terms and uses f>=2n-2d+4 and B<=6d. More precisely retain 3 B_X+4 B_I instead of 4B in the intermediate estimate if the bad-site distribution is known.

For original diameter minimizers with D>=160 and delta->0, D delta->infinity, the earlier disk-overlap estimate d<=7n/(D delta) implies

    nu(H)/n >= 13/37 - 784/(37 D delta) + 20/(37n).

The asymptotic fraction 13/37 = 0.351351... exceeds 25/73 = 0.342465... . Every edge of the matching simultaneously excludes every positive rational squared-distance denominator q<1/(2delta+delta^2).

## Scope and next exact obligation

The proof is a strengthening of a necessary condition on original triangle-free optimizers. The density input uses actual optimality but the new rim argument itself is purely local. It does not rule out the matching by global optimality, improve the fixed-8/D bound via the displayed error estimate, or give the unrestricted exact triangle theorem. In particular, small uniform expansions of triangular patches still obey this matching bound and need not be optimizers. A useful next step is to couple these singleton rim incidences to the contact skeleton or an exact fixed-cardinality exchange, rather than merely optimizing constants in the necessary matching bound.

No native check or submission claimed.
