# A quantitative lower bound in the number of distinct outsider radii

Let B consist of all m≥3 sites of a finite planar set A on a specified circle of radius r>0. Put X=A∖B, k=|X|≤m/2, and let s≥1 be the number of distinct positive distances from the centre to the sites of X. Write R for the number of realized distances whose unordered multiplicity in A is at most |A|. Then

    32 (1+R/m) ≥ min(s, m^(1/15)).

In particular R/m tends to infinity for any sequence with m and s both tending to infinity. The preceding fixed-s argument gives a sharper leading coefficient when k=o(m).

## Proof

Put h=1+R/m and let D be the number of nonzero realized distances. Every distance outside the rare set uses at least |A|+1 distinct unordered pairs. Consequently D≤R+|A|/2≤hm.

For a comparison of an internal chord population with one observer, or of the spoke populations of observers at two distinct radii, use the angular set V consisting of the m base arguments and the one or two relevant observer arguments. Its size N lies between m and m+2. The m base angles have at most 2D+1 ordered angular differences because each nonzero chord corresponds to at most two oriented angles. Adding two angles creates at most 4m+4 additional ordered differences. Thus |V−V|≤2D+4m+5≤8hN for m≥3.

As proved in the companion note, each relevant pair of length spectra shares at most 1+12(8h)^4(m+2)^(2/3) ≤ 100000 h^4 m^(2/3) labels. This application uses distinct unordered radius pairs, including the internal pair {r,r} versus {r,ρ} with ρ distinct from r and from zero. It applies simultaneously as a uniform upper bound; each comparison can use a different V. Denote its last real upper bound by U.

Choose one observer from each of any t distinct radii, 1≤t≤s. The old-popular and new-popular mass bounds are independent of t. Counting the old labels and the chosen spoke labels and subtracting intersections gives

    R ≥ ceil((m−1)/2) + t m/2 − (2+t+binom(t,2)) U − 2c − (k−1)
      ≥ t m/2 − 3t² U − 2,

where c≤1 records whether the centre belongs to X. The overlap coefficient is bounded by 3t² for t≥1. The second line also uses 2k≤m. Whenever t≤m/(12U), this gives R≥tm/4−2 and hence h≥t/4 because m≥3.

Put W=m/(12U)=m^(1/3)/(1200000 h^4). If W<2, then h^5≥h^4>m^(1/3)/2400000. If W≥2, choose t=min(s,floor(W)). When s≤floor(W) we obtain 4h≥s. Otherwise t≥W/2, so h^5≥m^(1/3)/9600000. Each case implies the claimed single inequality because 32^5 exceeds 9600000.

The exponent 1/15 uses the fourth power of the angular doubling constant in the existing cosine-overlap estimate. Neither exponent optimality nor independence of the radial classes for an arbitrary fixed m is asserted.

## Dependencies and status

The planar cosine-gap and translated-grid estimate is due to the finite angular overlap argument already recorded in W50 at 8ca6993a9a006f69b544e6b4b966c69638c7241c, notes/concentric-circle-spectrum-overlap.md. The companion arbitrary-core note derives the old and new frequency budgets with all possible outsider–outsider pairs present. This is an ordinary mathematical proof. Source candidates for its physical finite incidence inputs are under circle-extra-radii. The numerical power-law statement has no stock Lean receipt yet.
