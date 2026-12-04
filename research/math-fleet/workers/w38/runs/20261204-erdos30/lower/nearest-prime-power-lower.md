# A lower bound from prime powers on either side of the square root

Let h(N) be the maximum size of a Sidon subset of the N integers from 1 to N. For every positive prime power q and every nonnegative integer N,

$$
h(N)\ \ge\ \sqrt N-|q-\sqrt N|.
$$

For q²≤N there is the stronger bound h(N)≥q+1. For N<q² the construction gives the integer inequality (q²−1)h(N)≥qN. These bounds concern actual sets of integers.

Bose's construction gives a modular Sidon set D of size q in the cyclic group of order M=q²−1. One obtains it by taking the discrete logarithms of θ+a over all a in the base field, where θ belongs to its quadratic extension and lies outside the base field. Distinct unordered pairs have distinct products because the product determines both the sum and the product of the two base-field inputs. This is the field-side argument credited in BoseChowlaField.lean.

Translating D so that it contains zero and lifting into [0,M] allows both representatives of zero. For equal integer sums, the modular Sidon property matches the two pairs of residues. If matched residues have different lifts, they must be 0 and M. The two summands on each side belong to [0,M], so equal sums then force the crossed equality of endpoints. Thus there are q+1 marks in [1,M+1] after translation by one. This proves the first bound by inclusion into [1,N]. The inequality h(q²)≥q+1 is classical. Ruzsa describes its historical attribution and a proof by cutting a gap in Singer's construction in Section 3 of his survey, DOI 10.1112/jlms.70702.

For 0≤N≤M, translate a fixed arc of N consecutive residues through all M positions. Each of the q marks belongs to exactly N translated arcs. The total number of occupied positions across the arcs is therefore qN. Any intersection lifts, in arc order, to an integer Sidon subset of [1,N]. Indeed equality of two lifted sums implies equality of the modular sums, and the arc representatives are injective. Some arc contains at least the average number of marks, which gives M h(N)≥qN.

Put x=√N. If q≤x, then h(N)≥q+1≥x−|q−x|. If q>x, then N≤q²−1 and h(N)≥N/q. The identity N/q−(2x−q)=(q−x)²/q proves h(N)≥2x−q=x−|q−x|. In particular the deficit in h(N) is at most the distance from √N to the nearest prime power, whether the nearest prime power is above or below √N.

This reduction gives the subpolynomial lower error conditionally on subpolynomial distance to a prime power. That number-theoretic assertion and the upper bound for Erdős 30 remain open here.
