# A uniform 5-power conductor reduction under dyadic support

**Theorem.** Let \(m=6\cdot5^d\), \(d\ge1\). Suppose an \(n\)-site planar configuration with \(n\ge5\) has all realized equal-length rotations in \(\mu_m\). In a diameter frame with endpoints \(0,1\), additionally suppose each nonzero displacement \(v\) has \(v/\bar v\) a unit outside the primes above two of \(\mathbb Q(\zeta_m)\). Then it has at least two rare distances. The additional dyadic hypothesis has been independently established at conductors 30 and 150. A uniform proof of that hypothesis for all \(d\) is outside this result.

Write \(K_d=\mathbb Q(\zeta_{6\cdot5^d})\). Dyadic support reduces all unit-modulus doubled directions to \(\mu_{6\cdot5^d}\langle g\rangle\), where \(g=(1+\sqrt{-15})/4\). Indeed \(2\) has order \(4\cdot5^{d-1}\) modulo \(3\cdot5^d\), by the order of 2 modulo 5 and \(2^4-1=15\) being divisible by 5 exactly once. Consequently there are two unramified dyadic places, exchanged by conjugation in the subfield \(\mathbb Q(\sqrt{-15})\), and \(g\) has valuations \(+1,-1\). Dividing out the corresponding power of \(g\) leaves an everywhere-unit with all conjugates of modulus one, hence a root of unity. Here \(K_1=\mathbb Q(\zeta_{30})\), \(K_2=\mathbb Q(\zeta_{150})\).

Assume there is just one rare length. W50's integral reciprocal, diameter maximality at every embedding, and matching-diameter results apply. In particular any nonreal \(w\) other than the anchors gives
\[
  a=w/\bar w,\quad b=(1-w)/(1-\bar w),\quad c=b/a\in\mu_m\setminus\{1\},\quad
  w=(1-b)/(1-c).
\]
At every embedding the two chord lengths for \(a,b\) are strictly smaller than the chord for \(c\).

## Nonreal sites outside the base field

Choose the first layer \(K_j\), \(j>2\), containing the three directions \(a,b,c\) of a site outside \(K_2\). The five automorphisms over \(K_{j-1}\) on any nonfixed direction \(u=\zeta g^t\) give exactly \(u\mu_5\). On a full grid the average of \(|1-u\eta|^2\) is 2. If \(c\) is nonfixed, at least one of \(a,b\) is nonfixed, contradicting strict comparison on averaging. If \(c\) is fixed, both other directions are nonfixed. Choose an embedding taking \(c\) to its primitive phase nearest 1 and extend it to the full field. The five images of \(b\) include a point of real part at most \(-\cos(\pi/5)<-1/2\); strict comparison forces \(\Re c<-1/2\). The only order permitting this for that primitive image is two. Thus \(c=-1\), and \(w=(1+u)/2\) lies on the circle with diameter \(0,1\), for \(u=a\).

In this case \(1-u\) and \(1+u\) have no finite support away from two: the reciprocal anchor spokes \(1/(1-w)\) and \(1/w\) give \(2/(1-u),2/(1+u)\) integral, while \(u\) itself is dyadic. Suppose \(u=\zeta g^t\), \(t\ne0\), whose primitive phase first appears at layer \(j\ge3\). The relative field norm of \(1-u\) from \(K_j\) to \(K_1\) is \(1-u^{5^{j-1}}\), again a dyadic unit. The element \(u^{5^{j-1}}\) is a root factor in \(\mu_{30}\) times \(g^{5^{j-1}t}\). The absolute conductor-30 exponent bound for such dyadic S-unit solutions (dyadic-exponent-bound.md at the pinned root source) gives \(5^{j-1}|t|\le17\), contradicting \(5^{j-1}\ge25\). This bound also follows directly from the displayed norm estimate used in that chart, as the odd numerator for a dyadic unit is 1. Therefore every nonreal site outside \(K_2\) is on the diameter circle with a **torsion phase** \(u\) outside \(K_2\), of order divisible by 125.

## Configurations with a high nonreal circle site

Fix \(w=(1+u)/2\) with \(u\notin K_2\) as above. For an observer \(p\in K_2\), write \(v=2p-1\). The doubled displacement equals
\[
 D=\frac{u(u-v)}{1-\bar v u}.
\]
In the top degree-five extension containing \(u\), each automorphism sends \(u\) to \(\eta u\) and \(D\) to \(\eta^eD\) for one \(e\) and all \(\eta\in\mu_5\), because \(D\) is a dyadic direction and \(g\) fixed. If \(v\ne0\), compare coefficients on these five inputs:
\[
 \eta^2u^2-\eta vu=\eta^eD(1-\eta\bar v u).
\]
The nonzero supports \(\{1,2\}\) and \(e+\{0,1\}\) modulo five coincide only for \(e=1\). The coefficient of \(\eta\) gives \(D=-vu\), and that of \(\eta^2\) gives \(v\bar v=1\). The coefficient comparison uses only that a polynomial of degree at most four vanishing at the five distinct roots is zero, after reducing powers modulo five. Thus every low observer lies on this circle or is its center.

For a real nonanchor \(x\), let \(\lambda=(x-w)/(x-\bar w)\) and \(\gamma=\lambda/u\). Equations in the real-site paragraph of dyadic-support.md, now with \(c=-1\), make \(1\pm\gamma\) dyadic units. If \(\gamma\) is nontorsion then the preceding norm descent puts it in \(K_2\). But
\[
  2x-1=\frac{u-\gamma}{1-u\gamma}.
\]
Under every embedding \(|2x-1|<1\), forcing \(\Im(u)\Im(\gamma)>0\) there by subtraction of the two squared absolute values. The five images of \(u\) with \(\gamma\) fixed have imaginary parts of both signs, a contradiction. Therefore \(\gamma\), and hence \(\lambda\), are torsion. By the strict torsion chord comparison for a single circle/line pair (all-order-torsion-lens.md, 29c8ab3a9094d9fbc41c03b615328fcd6f1d5f24), either \(x=1/2\) or \(x=\Re w\); the third alternative \(u\in\mu_{120}\) is excluded by \(125\mid\mathrm{ord}(u)\).

If the only real nonanchors are the center, the entire configuration lies on this circle plus its optional center, a previously solved case. Otherwise fix \(x=\Re w\ne1/2\). For any low nonreal observer \(p\in K_2\), \(v=2p-1\) is nonreal, and \(2x-1=(u+u^{-1})/2\). Its doubled displacement \(D\) must obey on the same five-point orbit
\[
  \eta^2u^2-2v\eta u+1=
       \eta^eD(\eta^2u^2-2\bar v\eta u+1).
\]
Equality of the three-element supports \(\{0,1,2\}\) and \(e+\{0,1,2\}\) forces \(e=0\). Comparing the constant and linear coefficients gives \(D=1\) and \(v=\bar v\), contradiction. Thus all nonreal sites in this branch are high circle sites sharing this projection. There are at most two of them, plus the two anchors, the center and the one other real projection. The resulting at-most-six-site configurations are covered by the previous unconditional small-size proofs.

## When all nonreal sites belong to \(K_2\)

A nonreal \(w\in K_2\) necessarily occurs among the 130 sites of the exact conductor-150 anchor chart regardless of the ambient conductor: its \(a,b,c\) also belong to \(K_2\), their root factors lie in \(\mu_{150}\), and all anchor and conjugate conditions still hold. The complete chart gives orders \(2,3,5\) for \(c\), in counts 96,14,20.

Suppose a real nonanchor \(x\notin K_2\) exists. For any such \(w\), define \(\gamma=((x-w)/(x-\bar w))/a\). The formula \(x=w(1-\gamma)/(1-a\gamma)\) makes \(\gamma\notin K_2\). On its top five-point orbit, \(w,a,c\) stay fixed, and \(\gamma\) traverses a translate of \(\mu_5\). Since \(x\in(0,1)\) at every embedding, \(\gamma\) must remain in one open arc of the circle with endpoints \(1,c\): the Möbius function from the real projective line to the unit circle sends the interval endpoints \(0,1\) to precisely \(1,c\). On some embedding the distance, in turns, between these endpoints on the smaller arc is at least \(1/5\) (orders \(2,3,5\)). Neither open arc of these endpoints can then contain a full five-grid, since this requires length strictly greater than \(4/5\). This contradiction places every real site in \(K_2\). The collinear case needs no nonreal anchor.

Finally, if every site is in \(K_2\), all ratios of equal nonzero displacements are roots of unity in \(K_2\), hence belong to \(\mu_{150}\). The completed conductor-150 theorem applies, proving the conditional tower statement.
