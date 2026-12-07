# Direct placement of the largest unplaced band for nearly equal row sums

Use condition (1) in matching-band-descent.md. In this class, sorting any inverted pair at distances d<e with e−d≥2 strictly decreases the permanent for sufficiently large orders. In particular a nonidentity permutation in this class admits a decreasing move that places its largest unplaced rank in its final position.

To verify the first assertion, interpolate the two values as in the matching-band proof and let D=e−d. The constant term in the difference of the cofactor band sums is D+o(D+1). The two linear perturbation sums in v−1 change only at O(D) endpoints; each quadratic sum is o(1). The h endpoint errors are O(D/n)+o(1). The same trace test for Φ now has operator norm at most 2 at all bands, hence its negative contribution is bounded by √2+o(1). For the first power T the full-swap integral, up to o(1), is

    [2(n−d) f_mid−2(n−e) f_mid]/n²−D/n = O(D/n),

where f_mid is the common average of the two swapped weights. The accumulated o(1/n) cofactor remainder is still o(1) per band. Therefore

    n²/(4[f(d)−f(e)]) · log[per F / per(sorted F)]
        ≥ D−√2−o(D+1),

positive uniformly for all D≥2 along the sequence.

Now let r be the largest index with f(r)≠r. Every value above r is correctly placed; the value r is therefore at some d<r and f(r)<r. Swap the two bands d,r. We have just handled r−d≥2. For r−d=1 and 2d≥n use the matching-band theorem. The remaining configuration r=d+1, 2d<n is incompatible with the row-sum hypothesis at large n. In fact r≤floor(n/2)+1, so the inner floor(n/2) weights have the same sum as the naturally ordered ones up to O(n); at most one value crosses that cutoff. A middle row then has sum n²/4+O(n), whereas the required row sums are n²/2+o(n^(3/2)).

This is a one-step exclusion of an optimizing permutation in the indicated class. A long sorting sequence need not remain in the class.
