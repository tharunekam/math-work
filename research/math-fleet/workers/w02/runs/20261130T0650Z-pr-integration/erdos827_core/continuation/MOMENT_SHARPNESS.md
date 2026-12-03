# Sharpness of the phase moments with and without a predicted singleton

For a chord of a 37-point planar set with no three collinear and no four concyclic, let \(Q\) be its 35 completion phases and \(\zeta=\prod_{q\in Q}q\). Each phase occurs once, none is \(+1\), and two distinct completions have equal circumradii exactly when their phases are inverses. Write \(M_j=\operatorname{Im}(\sum_{q\in Q}q^j-\zeta^j)\). Here the first \(h\) moments are the consecutive orders \(1,\ldots,h\).

1. The seventeen-moment criterion is sharp for an individual chord. An actual 37-point general-position example has \(M_1=\cdots=M_{16}=0\), \(M_{17}\ne0\), and **35 distinct circumradii** at that chord.
2. If a derivative-predicted singleton exists, only sixteen moments are required. More precisely, saturation is equivalent to \(\zeta\in Q\) and \(M_1=\cdots=M_{16}=0\). This count is also sharp. An actual general-position example has \(\zeta\in Q\), its first 15 moments vanish, its sixteenth does not, and all 35 circumradii are distinct.

These are individual-chord statements under general position. The constructions establish sharpness for that setting. They do not impose the no-rainbow five-set hypothesis of the Erdős 827 endpoint.

## Why sixteen moments suffice with a prediction

The derivative criterion predicts a completion \(c\) exactly when \(q(c)=\zeta\). If it exists it is unique. Remove \(\zeta\) and call the resulting set of 34 phases \(U\). Its product is one, and the tests say its first sixteen power sums are real. Newton's identities make \(e_1(U),\ldots,e_{16}(U)\) real. Since all phases have modulus one and product one, \(e_{34-j}(U)=\overline{e_j(U)}\). The middle coefficient \(e_{17}(U)\) is real automatically, hence the monic polynomial with these roots has all-real coefficients. Thus \(U\) is invariant under conjugation. There can be no real root since \(+1\) is absent and a single \(-1\) would contradict the even cardinality of a set whose nonreal roots occur in pairs. Its 34 phases therefore form 17 reciprocal pairs and the removed completion is the singleton. Conversely a saturated chord has a predicted singleton and every moment vanishes by cancellation within each pair.

## Two exact unit-circle constructions

Put \(t=e^{i\pi/5}\), of order ten. For the degrees \(m,n\) below let \(A\) be the roots of \(z^m=t\) and \(B\) the roots of \(z^n=t^{-1}\). Both sets consist of distinct unit roots. Neither contains \(+1\) or \(-1\). If they shared a point it would be an \((m+n)\)-th root of unity, forcing \(t^{m+n}=1\). The two degree sums below are 36 and 34, both coprime to 5. Thus \(A\) and \(B\) are disjoint.

Their union contains no inverse pair. Within either orbit an inverse pair would imply \(t=t^{-1}\). Across the orbits, \(z\in A\) and \(z^{-1}\in B\) imply \(z^m=z^n=t\), hence \(z^2=1\) because \(n-m=2\). Both real roots were excluded.

**Seventeen without a prior singleton prediction.** Take \(m=17,n=19\). The products over \(A\) and \(B\) are \(t\) and \(t^{-1}\). Remove any root \(r\) from their union to get a 35-point phase set \(Q\). Its product is \(\zeta=r^{-1}\). Adding the reciprocal of this product recovers \(A\cup B\). Each orbit has zero \(j\)-th power sum unless its degree divides \(j\), by the sum of a geometric progression. Hence the augmented power sums are zero for \(1\le j\le16\), while the seventeenth is \(17t\), of nonzero imaginary part. The imaginary part of the augmented \(j\)-th power sum is exactly \(M_j\), since \(\operatorname{Im}(\zeta^{-j})=-\operatorname{Im}(\zeta^j)\). No remaining phases are reciprocal. This example also shows that sixteen moments alone can fail to imply \(\zeta\in Q\).

**Sixteen with a prior singleton prediction.** Take \(m=16,n=18\). The products are \(-t\) and \(-t^{-1}\), giving product one on the 34-element union. Adjoin the new point \(-1\) to form \(Q\). Its product is \(\zeta=-1\), so the prediction holds. In \(M_j\) the added singleton exactly cancels the subtracted \(\zeta^j\). The residual orbits have zero power sums for \(1\le j\le15\), while their sixteenth power sum is \(16t\). All 35 corresponding circumradii are distinct, including the radius of the right-angle completion.

## Realizing the prescribed phases in general position

Fix \(a=0\), \(b=1\). For each desired \(q\ne1\) choose \(e^{i\theta}\) with \(e^{2i\theta}=q\). For every nonzero real \(s\) put \(v=s e^{i\theta}\) and \(x=v/(v-1)\). Then \((a-x)/(b-x)=v\), giving the specified phase. The parameter line avoids the pole \(1\) because \(\theta\not\equiv0\bmod\pi\). The Möbius transformation maps that line, with infinity included, to a nondegenerate circle through 0 and 1. The available completions are precisely that circle with the endpoints removed. Distinct phases determine distinct circles, since the inverse transformation gives distinct real lines through the origin.

Pick the 35 completions inductively. The new phase circle contains only the two chord endpoints from the previously chosen point set: two distinct circles through those endpoints meet nowhere else. Consequently it coincides with no circle through an earlier triple. Every circle through an earlier triple and each line through an earlier pair meet the new circle in at most two points. Avoiding this finite set and the endpoints leaves infinitely many choices for the next completion. This proves both examples have actual planar realizations with no three collinear and no four concyclic. At the distinguished chord all their radii differ because they have no pair of distinct reciprocal phases.
