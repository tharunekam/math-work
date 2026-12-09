# A positive spectral realization in the known matching-size-three case

[Wästlund's original paper](https://arxiv.org/abs/2602.07563) already proves the conjecture for `k<=3`; this is a structural reformulation of that known case, not a newly solved target. It suggests what a possible all-size positive pair-state representation would need to accomplish.

Put `x=1/(m-1)`, `y=1/(n-1)`, with `m,n>=3`. The normalized numerator's reciprocal characteristic polynomial at `k=3` is

\[
 p(z)=(z-1/3)(z-2/3)(z-(1+x+y)/3)-2xy/27.
\]

It is exactly the characteristic polynomial of

\[
 T=\begin{pmatrix}1/3&2x/3&0\\0&2/3&y/3\\1/3&0&(1+x+y)/3\end{pmatrix}.
\]

All entries are nonnegative. Its row sums are `(1+2x)/3`, `(2+y)/3`, and `(2+x+y)/3`, respectively, at most `2/3`, `5/6`, and `1` because `x,y<=1/2`. The induced infinity norm is therefore at most one. Every eigenvalue lies in the closed unit disk, so this gives the known zero-free open disk after the already derived determinant reduction. The exact symbolic script reconstructs the numerator directly from the original triangular array, rather than assuming a numerical eigenvalue match.

The three states can be indexed by the pairs `(1,2),(1,3),(2,3)`. At infinite dimensions the diagonal entries become `1/3,2/3,1/3`, matching the pair-difference multiplicities in the general limiting spectrum. No analogous substochastic realization for arbitrary `k` has been established here.

## One natural generalization that fails

Within each row `i` of the spectral quotient, consider the angular Pascal columns `E_(i,r)(j)=binom(i-r,j-r)*(m)_j` for `j>=r>=1`. Conjugating the natural quotient by these block matrices does not give an entrywise nonnegative realization: already `k=m=n=3` its `(2,3)` entry is `-7/18`; at `k=m=n=4` it has sixteen negative entries. Alternating the Pascal signs also fails. The exact values are in `pascal-quotient-check.json`. This rules out that specific change of basis, not a different positive realization.
