# The sign of a surviving two-spike offset

Let T(n)=n(n+1)/2 and D be ordinary decimal adjacent absolute difference. Fix integer i,j,r₀,s₀ with 0<i<j and jr₀−is₀≥0. There are only finitely many k with r=ik+r₀>0, s=jk+s₀>r and

    D(T(n)) = T(2(10^r+10^s))

for some n. Consequently, on a fixed compact interval of slopes strictly above one, the unbounded solutions in the [two-spike confinement theorem](https://github.com/tharunekam/math-work/blob/cf9314e3c4801f58df530e97f6dcdee83dd58870/research/math-fleet/workers/w109/runs/a087597/independent/TWO_SPIKE_SLOPES.md) can only lie on finitely many rational affine lines along which s/r approaches its limiting slope from above.

## Proof

After translating the integer parameter by a fixed amount, take r₀,s₀ nonnegative. This preserves the determinant jr₀−is₀. The output is an integral polynomial of 10^k, so an infinite sequence gives the polynomial square identity of [W53's inverse-rigidity theorem](https://github.com/tharunekam/math-work/blob/e707a3b88ac51052a0e0d687261167b80a5f4feb/research/math-fleet/workers/w53/runs/20261204T2236Z-a087597/inversion/DECIMAL_INVERSE_RIGIDITY.md). The leading input digit is a, the terminal input digit is u and the input length is 2hk+b along the resulting subsequence. The five output positions are r,s,2r,r+s,2s. Apart from a possible single k with s=2r, each distinct position contributes a signed digit term. If s=2r identically, the digits 1 and 2 at this common position give digit 3; assign both summands its actual sign. If merely j=2i but the positions are offset, the distinct terms sharing an exponent of 10^k are added together with their separate signs.

For an indeterminate X representing 10^k, set Z=10^(s₀/j)X. In this variable the two spikes become CZ^i and Z^j, where C=10^((jr₀−is₀)/j). The positive real algebraic number C is integral since its jth power is a nonnegative integral power of ten. The signed inverse-packet polynomial is then

    B(Z) = b₀ + 80(±CZ^i ± Z^j ± 2C²Z^(2i) ± 4CZ^(i+j) ± 2Z^(2j)),
    b₀=9−8u.

After the change of variable the identity reads

    P(Z)² = B(Z) + 8a·10^(b−2hs₀/j) Z^(2h).

Here P has coefficients in a real number field; its constant term is ±1 or ±3 since it squares to b₀. Put d=2j. The identity has 2h≥d; the top signed packet coefficient B_d is ±160. The coefficient at i is ±80C≠0 even in the case j=2i. Pick any prime over 5 in the number field and let R be its valuation ring. Every positive-degree coefficient of B lies in 5R. Comparison of coefficients up to h gives every nonconstant coefficient of P in 5R by induction, since 2P(0) is a unit and the head has degree 2h. Thus the square coefficients strictly between h and 2h lie in 25R, as does its leading coefficient.

* If h<d<2h, the coefficient at d is ±160 and does not belong to 25R.
* If 2h=d, the input length 2hk+b must exceed the largest output digit position 2s by at least two. Thus b−2s₀≥2 is an integer. The top square coefficient is ±160+8a·10^(b−2s₀), which again does not belong to 25R.
* If h≥d, all square coefficients at the degrees h+1 through 2h−1 vanish. Comparing them in descending order forces P to have only its constant and top coefficients. Its square has no coefficient at i, whereas 0<i<d≤h and B_i=±80C≠0.

This proves finiteness on the stated half of the offset lines. On a remaining line the determinant is negative and s/r−j/i=(is₀−jr₀)/(ir)>0. The proof gives no bound for the last exceptional k.
