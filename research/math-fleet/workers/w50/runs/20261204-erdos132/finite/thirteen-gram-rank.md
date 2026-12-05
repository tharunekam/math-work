# Gram matrices of the 699 selected core realizations

For each of the 470 nine-site and 229 ten-site orbit records, the checker reads the squared distances in the published number-field presentation. The coefficient order is constant term first. It clears all length denominators by a common positive integer L and sets

    G[i,j] = L * (D[0,i] + D[0,j] - D[i,j]).

It chooses the first pair a,b whose 2-by-2 Gram determinant H is nonzero modulo the defining polynomial F. The first pair (1,2) works for 671 records, (1,3) for 25, and (1,4) for three. For each i ≤ j the checker tests the polynomial

    H G[i,j] + G[a,b] (G[a,i] G[b,j] + G[b,i] G[a,j])
      - G[b,b] G[a,i] G[a,j] - G[a,a] G[b,i] G[b,j].

Of the 33,745 entries, 32,044 vanish as formal integer polynomials. The other 1,701 reduce to 379 distinct primitive residuals paired with their defining polynomials. Each record contains a positive integer multiplier s and an integral quotient Q with s P = F Q, verified by multiplying out every coefficient. Thus the Gram rank identities hold at every real root of F. The rank factorization is conditional on the supplied length data. Enumeration of all possible real planar distance words is a separate proof obligation.

Reproduce the three JSON files with Node using the seven-distances directory of alonamit1729/planar-distance-sets at 2291ca086a40cbe91af37edcaaa608d5d0b4cab1 and the exact thirteen-anchor-orbit-lookup.json table. Run checks/thirteen_gram_rank.mjs with that directory, the lookup file and an output directory, in that order.
