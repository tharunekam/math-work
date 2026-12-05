# Exceptional primitive points on the quartic

For q = p^k ≥ 5, at most eight primitive places on the normalized open quartic satisfy the exceptional equation G = 0. There are no such places in characteristic two or in extension degree k ≥ 5.

Let x be a primitive element of the quadratic extension of F_q and y=x^q. Its norm n=xy generates F_q×, so n is outside {0,1,−1}. Its trace is t=x+y. Write F=nt²−n²−n−t and G=t³−5nt+n+n². The identity F+G=t[(t−5)n+t²−1] holds in every characteristic.

At t=0 the first equation gives n(n+1)=0. At t=2 it gives (n−1)(n−2)=0, while G=(n−1)(n−8)=0. These would imply n=2=8 and then n(n+1)=6=0. Thus t differs from both 0 and 2. In characteristic two the common-root eliminant of QuarticResultant.lean reduces to t⁵(t−1)². The only remaining possibility is t=1, where F=0 implies (n−1)²=0. This rules out every even q.

At t=5 the sum F+G becomes 120, forcing the characteristic to be 2, 3 or 5. In characteristic 3 or 5 this trace is 2 or 0. Thus t also differs from 5. It follows that n=(1−t²)/(t−5). Substitution yields

    (t−5)² F(t,(1−t²)/(t−5)) = −(t−2)P(t),
    P(T)=T⁴−2T³−5T²−12T+2.

Off the three excluded traces, the intersection of F=G=0 in the (t,n)-plane therefore has total length at most four, counting multiplicity. Indeed F+G is a unit times n−(1−t²)/(t−5), and the quotient reduces to the residual polynomial P. Passing to (x,y) has degree two via x²−tx+n; on the primitive locus x≠y, it is étale. Thus the total local intersection multiplicity upstairs is at most eight. On each branch of the normalization over a common zero, G has a positive order of vanishing. The branch orders sum to its local intersection multiplicity. This bounds the number of exceptional normalization places even when a plane point is singular.

Finally, n belongs to F_p(t). The equation x²−tx+n=0 makes the degree of x over F_p(t) at most two. The primitive element x has degree 2k over F_p. Because t lies in F_q, this forces [F_p(t):F_p]=k. Its minimal polynomial divides P, whence k≤4. More specifically, for a given p one only needs to examine factors of P of degree exactly k.

PrimitiveExceptionalTraces.lean formalizes the elimination of t=0,2, the characteristic-two obstruction, and the residual quartic equation. The normalization count and finite-field degree argument above are ordinary proofs.
