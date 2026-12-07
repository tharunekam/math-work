# A physical neighborhood half for the unique-active intermediate region

Suppose only the matching diagonal \(A_0\)–\(B_0\) is active. Write \(T=t_0,\ u=t_1\ge v=t_2,\ s=T+u+v,\ h=1/3-s,\ x_i=t_i+h,\ r=1/2-s\). Assume \(T\le1/6\) to guarantee sufficient passive mass for a possible refill. Every finite maximal triangle-free graph of minimum degree \(n/3\) in this configuration has a true fractional half of unordered energy at most
\[
    ru-(u-v)g +r d,\qquad
    d=\max(0,T-(u+v)/2),\quad
    g=\min\bigl(r,\max(0,1/6-T-(u-v)/2)\bigr).
\]
The assertion is valid for both signs of \(h\). If \(T\le(u+v)/2\), no refill is needed and that part needs no separate \(T\le1/6\) assumption. Nonnegative core mass gives \(r\ge0\) throughout the physical parameter domain.

## The real matching edge and the cheaper passive phase

Choose any true matching edge \(ab\). Each endpoint needs at least \(x_0=1/3-u-v\) neighbor mass from its own triple. Their \(X_0\)-neighborhoods are disjoint. Thus if \(P_a,P_b\) are their matching degrees then \(P_a+P_b\ge x_0\). The endpoint with larger matching degree \(P\) has an \(X_0\)-neighbor \(z\): it is not adjacent to its designated opposing landmark, and only \(X_0\) can contain a common neighbor with that landmark. This use of maximality works even if the simple lower bound \(x_0-P\) vanishes.

By triangle-freeness \(z\) misses all \(P\) outer neighbors of the endpoint. Its entire outer neighborhood has mass at most \(2T-P\). Its internal neighbors lie in \(X_1\cup X_2\) and have total mass
\[
       D\ge1/3-2T+P\ge1/3-2T+x_0/2=r+(u+v)/2-T.
\]
They form an independent set. At least \(D-x_1\ge1/6-T-(u-v)/2\) of them belong to the cheaper passive phase \(X_2\).

Take \(\min(D,r)\) internal neighbors, giving first priority to \(X_2\). If their mass is less than \(r\), add \(r-D\le d\) arbitrary passive vertices. This is possible because \(x_1+x_2-r=1/6-T\). Each added unit incurs at most \(r\) in unordered core-edge cost per unit. Add the independent union of all three outer \(A\) classes. The passive selection costs at most \(u\) per unit against this outer union, and at least \(g\) selected mass costs only \(v\) per unit. The resulting total mass is \(r+s=1/2\), with the stated edge bound.

## A certified rectangle with a strict margin

Throughout
\[
             3/5\le 6T\le39/50,\qquad
             69/100\le 6v\le6u\le21/25
\]
one obtains \(E\le391/20000=0.01955<1/50\) without any assumptions on the passive-pair densities.

Put \(a=6T,\ p=6u,\ q=6v,\ R=3-a-p-q\). Then \(6g=1-a-(p-q)/2\), since this number is positive and at most \(R\) on this rectangle. Multiplying the policy upper bound by 36 yields
\[
 B_1+R\max(0,a-(p+q)/2),\qquad
 B_1=2p+(1-a)q-p^2/2-2pq+q^2/2.
\]
The derivatives of \(B_1\) with respect to \(a,p,q\) are \(-q,\ 2-p-2q,\ 1-a-2p+q\), all negative. Its maximum in the first branch is \(3519/5000\), attained at \((a,p,q)=(3/5,69/100,69/100)\). On the positive-refill branch the derivatives of the extra nonnegative term in \(p,q\) are both \(-R/2-(a-(p+q)/2)\le0\). Reduce \(q\) first and then \(p\) to \(69/100\), preserving the order and branch. The resulting polynomial is \(a(81/50-a)\le(39/50)(21/25)=819/1250\). Comparing the two maxima and dividing by 36 proves the claim.
