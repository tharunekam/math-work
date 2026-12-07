# Rational predecessor tangents leave eight receiving-both families

Assume the stationary, support-minimal receiving-both configuration of FIVE_ACTIVE_PREDECESSORS.md, with coefficient \(K=8\). For a core vertex \(i\), let \(j\) be its unique strictly active predecessor. Fix any subset \(F\) of the active missing faces. Write \(m_{ij}\) for the sum of the third weights in faces of \(F\) containing \(i,j\). Write \(f_i\) for the sum of products of the other two weights in faces of \(F\) containing \(i\) and avoiding \(j\).

Define \(g=6r_j-8m_{ij}\). The stationary marginal gives

\[
p_jg\ge3r_i^2+8f_i.
\tag{1}
\]

Thus \(g\ge0\).

## Rational linear inequalities

For every rational \(k=n/d\) with \(n\ge0,d>0\), equation (1) gives

\[
\boxed{d^2g+3n^2p_j-6nd\,r_i\ge0.}
\tag{2}
\]

To prove it, multiply the left side by the positive \(p_j\) and apply \(p_jg\ge3r_i^2\). The result is at least

\[
3d^2r_i^2+3n^2p_j^2-6nd\,r_ip_j
=3(dr_i-np_j)^2\ge0.
\]

Consequently (2) is a valid linear inequality in the active weights and residuals. It can also be multiplied by a nonnegative coordinate or its complement.

The chosen rational values are \(1/3,1/2,2/3,1,3/2,2,3\). Two further quadratic inequalities follow from (1). We have \(p_j\le1\), and \(p_j\le U_h=1-r_h\) whenever the unique active predecessor \(h\) of \(j\) points to \(j\). Therefore

\[
g\ge3r_i^2+8f_i,\qquad (1-r_h)g\ge3r_i^2+8f_i.
\tag{3}
\]

All face-dependent terms may use a subset of the actual missing faces, so the implications hold for every complete family containing \(F\).

## Seven exact face-subset contradictions

| Required face mask | Required active missing faces | Weighted rows | Integer gap |
| --- | --- | --- | --- |
| 3 | \(acb,acd\) | 43 | 310,279,960 |
| 5 | \(acb,abd\) | 33 | 374,080,139 |
| 6 | \(acd,abd\) | 33 | 373,386,478 |
| 12 | \(abd,cbd\) | 50 | 142,176,212 |
| 20 | \(abd,ade\) | 62 | 10,627,767 |
| 24 | \(cbd,ade\) | 58 | 121,648,754 |
| 49 | \(acb,ade,cbe\) | 58 | 15,634,403 |

The six active face bits are \(acb,acd,abd,cbd,ade,cbe\), in increasing powers of two. Each listed certificate applies to every complete active family containing its required subset, and to every family containing the simultaneous swap \(a\leftrightarrow c,\ b\leftrightarrow d\) of that subset.

This covers fifty-two of sixty complete active families. The eight remaining masks are

\[
\boxed{1,\ 2,\ 4,\ 8,\ 17,\ 18,\ 33,\ 34.}
\]

They form four orbits under the swap. Every remaining family contains exactly one core-square missing face.

## Independent verification

The standalone verifier checks the semantic polynomial rows of FIVE_ACTIVE_QUADRATIC_EXCLUSIONS.md and FIVE_ACTIVE_PREDECESSORS.md, with (2) and (3) as the additional row families. It guards linearity when multiplying a row by a coordinate or its complement. It reconstructs constant, linear, squared and cross coefficients by exact interpolation.

All 22,242 independently reconstructed integer coefficients matched the separate symbolic discovery arrays. The 337 selected rows were combined with nonnegative BigInt multipliers. In each of the seven cases, the combined right side is strictly smaller than the minimum of the combined linear form over all 65 unit-box coordinates. The minimum strict gap is 10,627,767.

The verifier checks that every selected row is independent of weight-order assumptions. It enumerates every complete face family to reproduce the exact fifty-two/eight split.

The replay command is

\[
\texttt{node verify\_five\_active\_tangents.mjs}.
\]

The initial exact replay used the isolated JavaScript runtime while the native workspace was offline. Its receipt records source provenance and output. Kernel formalization remains pending.
