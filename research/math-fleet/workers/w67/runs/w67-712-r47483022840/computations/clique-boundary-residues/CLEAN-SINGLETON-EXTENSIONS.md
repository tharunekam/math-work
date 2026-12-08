# Clean extensions with singleton excess

Fix r≡2 mod 6, r≥8. Put u=r+1, B=binom(r+3,2), p equal to the limiting edge density, q=1-p, e=r-(r+1)p, m=P(a≥2), s=P(a=1), and U=E[a(r+2-a)]. All expectations may be taken along an extremizing subsequence on which the finite pattern probabilities converge. The finite unordered pair-count identity and codegree Jensen imply U≤2r+(r+1)(r−3)p−r(r+1)p². Every marked face contributes at least 2r. Thus U≥2rm+(r+1)s.

Call a u-face clean if a≤1. Write x=1−m, and let y and δ be the probabilities of an entirely clean (u+1)- or (u+2)-set, respectively. Define K=1+e²/[u² p q], D=2e/[u² p q], and C=2/[u(u+1)]. A clean face has one missing r-subface if a=0 and two if a=1. The probabilities of a clean extension and an absent or present r-root are (x+s)/u and (rx−s)/u. Conditional Cauchy on the two root colours implies that two clean distinct extensions of a common r-root have limiting probability at least K x²−D x s. The finite samples use different vertices; replacing by independent extensions costs at most 1/(n−r−1).

Here is the mixed-extension inequality for each k=u,u+1. If a clean k-face lies in a (k+1)-set containing a dirty u-face, that witness includes the added vertex. At least k−u+1 among the k possible deletions of old vertices retain the dirty witness. Alternately, condition on the common (k−1)-face: both clean extensions require a clean common root, and conditional Cauchy gives overlap at least q_k²/q_(k−1), where q_j is the all-clean probability. In the first step use the stronger two-colour overlap from above. The two inequalities are

    y/x ≥ 1−u + u K x−u D s,
    y/x ≤ 1−2/(u+1) + 2δ/[(u+1)y].

Every all-clean host of order r+3 has a∈{0,1} on its u-faces. On the omitted-pair graph, every degree of the excess is even: the sum of missing-triple multiplicities across the incident pairs is twice the number of missing triples at that vertex, and the baseline subtracts the even number r+2. The singleton graph is nonempty, has size 2 mod 3, and cannot have exactly two edges since it is simple and all its degrees are even. It therefore has ≥5 edges. Averaging gives δ≤B s/5. Hence

    m + [(D+C B/(5y))/K] s ≥ 1−(1−C)/K.

For r=8 it suffices to consider .873≤p≤7/8. The polynomial upper bound gives U≤.411712; its derivative is negative on that interval. Thus y≥1−10m≥1−10U/16>.74. Also D<.04 and C B/5=11/45. These give (D+C B/(5y))/K<.38<9/16, so U≥16[1−(1−C)/K]. Substitution and clearing positive denominators gives

    840 p²−1613 p+768 ≥ 0,
    p ≤ (1613−sqrt(21289))/1680 < .873269342294.

For all eligible ranks, the same argument gives
    r(r²−1)q² + [−r²+3r+3−4r/(r+2)]q −3 ≥ 0.
It suffices to consider 1/r≤q≤1/r+2/r³: the left polynomial at 1/r is −2(r−2)/(r(r+2)), and its slope on q≥1/r exceeds r². On that short interval U≤[2+2(1+1/r)²]/r≤4.54/r, so y≥1−(r+2)U/(2r)>.64. We have e≤(1+2/r+2/r²)/r<4/(3r), p≥3/4, D≤32/[9(r+1)²]<.044 and CB/(5y)≤(11/9)/(5·.64)<.382. The singleton coefficient is therefore <.43<(r+1)/(2r). This proves the displayed quadratic from U≥2r[1−(1−C)/K] throughout the critical interval; lower densities already satisfy it.

Lu and Zhao obtained strict gains below the de Caen endpoint for all even ranks. Eriksson's December 2026 preprint already derives a leading deficit of 2/r³ here. Both the previous result and this calculation have that leading term. The deficit given by this quadratic expands as 2/r³−14/r⁴+O(r⁻⁵), and the preprint's formula expands as 2/r³−24/r⁴+O(r⁻⁵). For a direct comparison set t=2(r−5)/[r(r+3)(r²+4r+6)]; substituting q=1/r+t in the new polynomial and using t<2/r³ reduces strict negativity to 5r³+20r²+21r−6>0. Actual kernel status and independent finite arithmetic checks are separate receipts.

Sources: https://doi.org/10.1137/070710615 and https://airr.science/papers/ARR-2026-4VWV24SCDF84AVKX/.
