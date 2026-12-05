# The final marked-curve rank

The curve with $(a,b,c)=(1,22861,38406481)$ has rational rank four. Write $e=(-ab,-ac,-bc)$ and $q=217132804$. The monic model has a rational point $P=(N/q^2,M/q^3)$, where

- $N=3511397093352506221049$
- $M=18564916498114661832682577984719983525$

The three integer values $N-e_iq^2$ are respectively $67743758115^2$, $1905\\cdot30860353403^2$ and $1905\\cdot4661523085669^2$. Their product is $M^2$. Thus the global square-class triple of $P$ is $(1,1905,1905)$. The original rational image is 5-dimensional. The independently computed local upper bound is 6-dimensional, and the class belongs to its remaining nonzero coset, recorded in `selmer-cover-cases.json`. This adds a fourth free direction. Both rational rank bounds consequently equal four. The standalone verifier uses exact integer arithmetic and the compressed descent ledger.

PARI/GP 2.17.2 found the point using `ellrank` at effort two. The rank certificate needs only its coordinates. Combining this point with the earlier 380 certificates gives the distribution 38 of rank two, 189 of rank three, 131 of rank four, 22 of rank five and one of rank six. It leaves the six-mark problem open.
