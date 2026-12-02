# Circulant cases of Shallit’s ninth 2014 problem

Let `f` be the zero-indexed fixed point beginning with 1 of the substitution μ given by `1→12, 2→23, 3→14, 4→32`. Write H_n(k) for the n-by-n integer matrix with entries f(k+i+j), with i and j starting at zero. Jeffrey Shallit asks whether every H_n(k) has nonzero determinant. The following proposition covers all those matrices that become circulant on reversing their columns. The unrestricted conjecture remains open in this analysis. [Original problem, slide 35](https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf)

**Proposition.** If f(k+i)=f(k+n+i) for 0≤i<n−1, then det H_n(k)≠0. This hypothesis is equivalent to the defining length-(2n−1) word having period n. After column reversal, H_n(k) is then a circulant with generating coefficients the first n letters, up to a cyclic shift and reading direction.

## Classifying the words

The complete set of adjacent pairs is `{12,22,23,32,31,14,42,41,21}`. Each occurs in μ⁵(1). Taking all adjacent pairs of μ(uv) over this set reproduces the same set, proving completeness by induction. If a factor length is at most 16, it starts at some offset 0,…,15 of μ⁴(uv) for an adjacent pair uv. Conversely each such candidate is a factor with the same starting-index parity.

The even-start length-four factors are `1223 1232 1412 1423 2312 2314 2323 3212 3223`. The odd-start factors are `2122 2231 2232 2321 2322 3122 3141 3142 3231 4122 4123 4231 4232`. Since the sets are disjoint, the period n in the hypothesis cannot be odd and at least 5. Its first four letters would recur starting at the opposite parity.

For n=2,3,4,6, the exhaustive block-pair check gives the following list of length-n initial words satisfying the period condition. The included `circulant_checks.py` verifies the lists by enumerating at most 144 positions per length.

| n | Initial words |
|---:|:---|
| 2 | 14, 21, 23, 32 |
| 3 | 232 |
| 4 | 2314, 3142 |
| 6 | Empty set |

For even n=2q, write its length-n initial word as W. There is an order-q instance with initial word V for which W is a cyclic rotation of μ(V). To see this for k=2t, compare the q−1 complete substituted letters at positions 2t,…,2t+2q−3 against those 2q places later. Since μ has four distinct images, the word of length 2q−1 beginning at t has period q. Its first q letters give V and W=μ(V).

For k=2t+1, the q−1 complete substituted letters beginning at 2t+2 give a length-(2q−1) word of period q beginning at t+1. Take V=f(t+1)…f(t+q). The first letter of W is the right letter of μ(f(t)), equal by the period hypothesis to the right letter of μ(f(t+q)). W continues with μ(f(t+1)…f(t+q−1)) followed by the left letter of μ(f(t+q)), so it is a cyclic rotation of μ(V).

By induction with the finite list, every period n≥4 under consideration is 2^m, and W is cyclically equivalent to μ^m(2). Indeed no odd period ≥5 is possible, period 6 is absent, and the two length-four words are μ²(2) and its rotation. A uniform substitution maps cyclic rotations to cyclic rotations.

## Nonvanishing of the circulant eigenvalues

Write P_m^a(x) for the polynomial with coefficients the integer letters of μ^m(a), in their natural left-to-right order as increasing powers. For n=2^m the determinant of interest is nonzero if and only if P_m^2(ζ)≠0 at each nth root of unity ζ. Rotating the coefficient word multiplies the evaluations by units, and reversing it permutes the roots up to units.

For j≥2, the four vectors of coefficients of P_j^a are linearly independent. At j=2 the rows `1223, 2314, 1232, 1423` have determinant +10. For the induction, if a combination with coefficients c=(c₁,c₂,c₃,c₄) vanishes at level j+1 as a polynomial, its left and right coefficient halves must vanish independently. The coefficient vectors of these halves in the independent level-j words are (c₁+c₃,c₂,c₄,0) and (0,c₁+c₄,c₂,c₃). Their simultaneous vanishing forces c=0.

At ζ=1 all coefficients are positive. For a primitive 2^s root of unity with 1≤s≤m, let r be the Parikh vector of μ^(m−s)(2), ordered by letter. At ζ all coefficients in blocks of length 2^s can be added componentwise. Modulo Φ_(2^s)(x)=x^(2^(s−1))+1 the result is the difference of the left and right halves of these aggregated blocks. This difference has degree less than 2^(s−1), so zero evaluation means every difference coefficient vanishes.

For s≥3, by independence at level s−1 this requires (r₁+r₃, r₂−r₁−r₄, r₄−r₂, −r₃)=0. With nonnegative integer counts it requires r=(0,t,0,t). The count vector for exponent m−s=0 is (0,1,0,0). Every positive iterate contains a 1 or 3, since each image does. Thus the requirement fails.

For s=2 the two difference coefficients are −r₁+r₂−2r₃−r₄ and −r₁−r₂+r₄. Their simultaneous vanishing likewise forces r=(0,t,0,t). For s=1 the single difference is −r₁−r₂−3r₃+r₄. The count vectors of μ^h(2) at h=0,1,2 are (0,1,0,0), (0,1,1,0), (1,1,1,1), giving −1, −4, −4. For all h≥3 the count vector equals 2^(h−3)(2,3,2,1), since every μ³(a) has counts (2,3,2,1). This gives −10·2^(h−3). All evaluations are nonzero.

The remaining orders are immediate. At n=1 the sole letter is positive. At n=2 each admissible root has two unequal positive letters, yielding nonzero evaluations at ±1. At n=3 the polynomial is 2+3x+2x². Its value at 1 is 7 and its value at a primitive cube root ζ equals ζ.

## Independent automaton checks

Walnut 4.0 evaluated the same classifications from the four-state SHAL word automaton. The elementary proof above uses its own finite factor checks and does not depend on Walnut. This note has not been formalized in Lean.

The predicate `shbad(d,x)` means `SHAL[x]!=SHAL[x+d]`. The exact accepted language of `shnper` is the positive powers of two together with three (leading zeroes allowed). `shnearroots` evaluates to TRUE, meaning every admissible root of order at least four actually equals μ^m(2) or its one-letter rotation. The direct inductive proof only needs cyclic equivalence.

```
def shq "d>0 & ~(Ex k<=x & x<k+d & $shbad(d,x))";
def shper "Ek $shq(d,k)";
def shnear "d>0 & ~(Ex k<=x & x+1<k+d & $shbad(d,x))";
def shnper "Ek $shnear(d,k)";
eval shallsq "Ad,k $shq(d,k) => ~(Ei i<d & SHAL[k+i]!=SHAL[d+i])";
eval shnearroots "Ad,k ($shnear(d,k) & d>=4) => (~(Ei i<d & SHAL[k+i]!=SHAL[d+i]) | ~(Ej j<d & SHAL[k+j]!=SHAL[d+1+j]))";
```

SHA-256 checksums are listed in `circulant_sha256.txt`. Walnut command files, the SHAL automaton, and the projected regular language are held beneath the adjacent `walnut` directory.
