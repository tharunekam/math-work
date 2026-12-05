# Explicit local collisions for every cubic polynomial enumeration

Let P(z)=az³+bz²+cz+d have integral coefficients with a>0. Choose an integer k so S=b−1+3ak>0. For any integer n put

    x = S+2+12an,
    w = 3a+2S+k+2(S+2)n+12an²,
    u = w−6a−3S.

Then there is the polynomial identity

    P(u+x) + P(u−x) + P(w)
      = P(u+x+2S) + P(u−x+2S) + P(w−4S).

For sufficiently large n all six indices are positive and arbitrarily large. The two index multisets differ because the largest right index then equals the largest left index plus 2S. P is eventually strictly increasing, so its two multisets of values differ as well. Each collision lies in a window of width Oₚ(√w) around w (with k fixed). Clearing denominators gives the same obstruction for rational cubic polynomials, and rescaling all outputs by any nonzero real constant or adding a common real constant preserves it.

## Derivation

For provisional variables s,x,u,w, write r=u−w. Move u+x and u−x each up by s, and move w down by 2s. The sum of the three indices is conserved. Direct expansion shows that the change in the sum of their squares is

    2s(2r+3s),

and the change in the sum of their cubes is

    6s[(2r+3s)w + r²+sr−s²+x²].

The change in the sum of P vanishes provided

    (2r+3s)(3aw+b) = −3a(r²+sr−s²+x²).

Take s=2S and r=−6a−3S; then 2r+3s=−12a and r²+sr−s²=36a²+24aS−S². The condition becomes

    12aw = 36a²+24aS−S²+x²−4b.

Substitution of x=S+2+12an and S=b−1+3ak yields exactly the stated integral w. Its leading term is positive in n², whereas x grows only linearly. This proves positivity, ordering, interval width and nontriviality.

For P(z)=2z³+z² with k=1 and n=2, the index triples are (173,61,147) and (185,73,123). They have equal sums of P-values. The same example works for any linear and constant terms added to this particular P.

A sequence agreeing eventually with a rational cubic polynomial on all indices of a single arithmetic progression is excluded as well: substitute the progression parameter into P and apply the construction above. This includes eventually polynomial quasipolynomials with a genuine cubic branch. The conclusion uses an actual polynomial law on that progression; mere convergence of the normalized enumeration in the regular R2 branch does not supply this hypothesis.
