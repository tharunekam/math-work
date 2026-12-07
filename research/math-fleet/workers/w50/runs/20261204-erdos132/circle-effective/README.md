# Effective bound for an arbitrary circle with many arbitrary exceptional sites

Let A=B∪X, where B consists of m≥3 distinct sites on a positive-radius circle, k=|X|, and B∩X=∅. Write R for the number of realized distances of canonical unordered multiplicity at most m+k. Let c be 1 if X contains the centre, and 0 otherwise. When 1≤k≤m/2,

    m ≤ 4R + 6k + 4c − 2 ≤ 4R + 6k + 2.

In particular if k=o(m) then R≥(1/4−o(1))m. This gives explicit finite constants by elementary correlation accounting together with the earlier signed-spoke polynomial bound. The existing independent W50 dense-circle theorem gives the stronger asymptotic coefficient 1/2−o(1), even for m≥δ|A|. This effective estimate is a separate route.

Identify the circular directions with the unit group in ℂ after a similarity. Write D=B/B, h=|D| and N(g)=|{b∈B : gb∈B}|. Then ∑N(g)=m², N(g)≤m, and ∑(m−N(g))=m(h−m). The two directions g,g⁻¹ generate the same old chord length d. For g not equal to 1 or −1 its multiplicity inside B is N(g); for g=−1 it is N(g)/2. In particular it never exceeds N(g). Identity g=1 has N(g)=m. A frequent length means multiplicity at least m+k+1.

An old length other than the centre's spoke length sees ≤2k edges from B to X, by intersection of two distinct circles. If e_X(d) is its within-X multiplicity, a frequent old chord therefore has N(g)+e_X(d)≥m−k+1. Identity satisfies this inequality with e_X(0)=0. At most 2R+2c exceptional ratios remain (canonically rare old lengths and the possible centre spoke). Each unordered pair in X contributes to at most two ratio terms. Consequently

    (h−2R−2c)(m−k+1) ≤ m²+k(k−1),
    h ≤ m+2R+2c+E,  E=(k−1)(m+k)/(m−k+1) ≤ 3(k−1).

Similarly, a frequent length not present among the old chords, other than the possible centre radius, needs ≥m−k+1 within-X pairs. There are therefore at most F=k(k−1)/(2(m−k+1))≤(k−1)/2 such lengths. These two bounds hold with k≤m and their rational E,F without the simplified final constants.

If 2h≥3m, then m≤4R+4c+2E≤4R+4c+6(k−1) and the conclusion follows. Otherwise each g∈D satisfies N(g)≥2m−h>m/2, by intersecting B/b and B/a for g=a/b inside D. For g,j∈D the >m/2 rows for g and j⁻¹ meet at some x∈B, so their ratio (gx)/(j⁻¹x)=gj is in D. Thus D is a finite subgroup, and B lies in a single coset of D. A finite subgroup of the unit circle of order h is the full regular h-gon: every element satisfies z^h=1, and there are exactly h such roots. Write t=h−m for the missing vertices. Every N(g)≥m−t, so each exceptional ratio costs at most t in deficit. On every other ratio m−N(g)≤k−1+e_X(d). Summing gives

    (m−2R−2c)t ≤ (h+k)(k−1).

If 4(R+c)≥m the theorem already holds. Otherwise m−2R−2c>m/2 and h+k≤2m, whence t≤4(k−1).

Take a noncentral extra site p outside the base circle. For the complete regular host write J for the number of p-spoke lengths absent from all full-host chords. Use the earlier signed-spoke estimate in [circle-with-outliers.md](https://github.com/tharunekam/math-work/blob/8ca6993a9a006f69b544e6b4b966c69638c7241c/research/math-fleet/workers/w50/runs/20261204-erdos132/notes/circle-with-outliers.md). A surviving new value is either rare, the exceptional centre radius, or one of the ≤F new frequent lengths. When p is off the reflection axes its h spokes are distinct and J≥⌈h/2⌉; deletion of t sites removes ≤t values. Hence h≤2(R+c+F)+2t. On a reflection axis, f=0,1 or 2 vertices are fixed. Every other value occurs in pairs, so deletion destroys at most (t+f)/2 whole new lengths. The earlier estimate gives h≤4J+4 for f=0, h≤4J+1 for f=1, and h≤4J for f=2. In all three cases h≤4(R+c+F)+2t+4. Subtract t, use F≤(k−1)/2 and t≤4(k−1), to obtain the stated bound.

If all extra sites lie on the base circle except possibly its centre, combine the whole circular set. Every positive chord has degree ≤2 there, whence multiplicity ≤ its number of circular sites. A centre adds spokes only at one radius. From one circular site there are ≥(m−1)/2 different distances, since each positive radius meets the base circle in at most two sites. All but at most c of these lengths are rare. Thus m≤2R+2c+1, which also implies the displayed conclusion when k≥1.

This is a conventional real-plane proof. CircleDifferenceRows.lean implements the finite difference-set subgroup and correlation arithmetic for arbitrary commutative groups in additive notation. The numeric all-regimes result and the kernel status are independently tracked. The existing dense-circle argument is at W50 commit 410cd1999542e3277f46e381b76d79ee7575fe26. The earlier quantitative one-outlier and regular-core bounds carry their original attribution.
