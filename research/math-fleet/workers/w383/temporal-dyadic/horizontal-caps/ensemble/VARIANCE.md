# An exponentially convergent correction to the variance of the raw cap sum

Here S(N) is the raw count of white-triangle cap heights in the finite singleton-right-half ensemble in [ENSEMBLE.md](ENSEMBLE.md). The center white count W(N) has the binomial law with parameters N−1 and one half. There is a single constant V such that
```
Var S(N) = (N−1)/4 + V + O(N·4^(−N/3)),
0.5901253357 < V < 0.5901263160.
```
The interval bounds the infinite series analytically. The finite ensemble does not change during this calculation. This variance describes all equally weighted finite left seeds; the all-white left seed is one member.

## Independence beyond the last h−1 observations

Put A(N,h)={d(N)≥h}. This event says that [-h+1,h−1] is white at N. Its 2h−1 output bits, in decreasing spatial order, each use one previously unassigned far-left initial bit, XOR a function of bits to its right. In particular A(N,h) has probability 2·4^(−h) for 1≤h≤N even after fixing all initial cells through the chronological center history of age N−h: that history uses only indices ≥−N+h, while the first fresh pivot is −N+h−1. This also follows by conditioning on *all* the initial inputs ≥−N+h. There are no free pivots beyond −2N+1. The h−1 only potentially correlated observations in W(N) are at ages N−1,…,N−h+1.

Write u(N,h,j)=Pr[center white at N−j | A(N,h)] for 1≤j<h≤N. Then
```
C(N)=Cov(W(N),d(N))=Σ_{h≤N}2·4^(−h) Σ_{1≤j<h}(u(N,h,j)−1/2).
```
The covariance sum has absolute value at most 1/9. The exact endpoint moments are
```
E d(N)=(2/3)(1−4^(−N)),
Var d(N)=2/3−(12N+2)4^(−N)/9−4·4^(−2N)/9.
```
They follow by summing the tails with weights 1 and 2h−1. Now use S(N)=W(N)+d(N).

## Which terms stabilize

The finite input word at N−j for the target interval is [-h+1−j,h−1+j]. When h+2j≤N it lies strictly left of the deterministic right edge at N−j. Its entire distribution is uniform, because all its leftmost input pivots, including the westernmost −N−h+1, belong to the free interval. Thus u(N,h,j) agrees exactly with u(h,j), the corresponding probability in an independent uniform spatial row. This stabilization is exact for every j<h whenever 3h−2≤N.

For every h,j the all-white target word has exactly 4^j inverse words after j steps. In one reverse step the two easternmost input bits are free; moving west, each new input is the specified output XOR the disjunction of its two already known neighbors. The stationary u(h,j) is the fraction of the 4^j inverse words with a white midpoint. For the other finite cases restrict that same enumeration to inverse words ending, from west to east, in a black bit followed by b−1 white bits, with b=h+2j−N>0. Those are exactly the prescribed eastern boundary bits of the singleton-right-half ensemble. All allowed words are equally likely.

Define C∞ by replacing u(N,h,j) with u(h,j) and summing over all h≥1. The discarded covariance tail after h=H is at most (H/3+1/9)4^(−H). Taking H=floor((N+2)/3), both C(N) and C∞ are within that distance of their common partial sum. Hence V=2/3+2C∞ has the displayed exponential convergence. For H=12, the central estimate 0.5901258258527756 has certified error at most 0.000000490082635. The probabilities in the finite sum are dyadic rationals with total denominator at most 2^45, so the computed covariance sum is represented exactly in binary; the elementary 2/3 conversion is safely smaller than the reported interval rounding.

The preimage checker computes the unrestricted and known-edge probabilities independently of the physical left-seed enumerator. Their first ten variances agree. For N=10, the latter traversed 524,288 seeds and obtained the exact sum of S of 2,708,821 and sum of S² of 15,484,449. Run `node check-variance-preimages.mjs 12` and `node check-variance-all-seeds.mjs` for the two calculations. The archived JSON includes all inverse counts, edge cases and physical totals.
