# A full basis in the second rational Picard twist

The two squareclasses s=1 and s=−3 in picard_classification.md suffice up to rational reparameterization and scaling of the direct gap. Explicitly, if s=s₀v² and δ/(4s) is a cube, substituting t=vT gives f_s(t)=v⁴ f_{s₀}(T). Consequently δ f_s(t) is 4s₀ f_{s₀}(T) times a rational sixth power and a rational cube. Thus it remains to give the second basis, with f=(t²−81)(t²+15), D=−12 f.

On the raw even Weierstrass model Y²=X³+2304 f² put
[
 P(t)=(4(t−9)(t−3)(t²+15),\ 8(t−9)(t²+15)(t³−9t²+21t−81)).
]
The sum and difference of P(t),P(−t) are the even and odd maps in picard_classification.md with s=−3, before transferring to the direct Fermat model. The odd curve there differs from the even one by the rational sixth power 6⁶, so its raw coordinates are f R/36,tHf/216. On the constant cover the even and odd maps have degrees 2 and 10. They have different parity. Their half sums have degree (2+10)/4=3, by invariance of the degree pairing under τ, which makes the parity directions orthogonal.

Apply the degree-three isogeny
[
 (X,Y)\longmapsto(X+4c/X²,\ Y(1−8c/X³)),\qquad c=2304 f²
]
to get points A(t), A(−t) on Y²=X³−432D². Their sum and difference on the constant cover have degrees 6 and 30. Each is primitive in its own integral parity subgroup since both degrees are squarefree. Every rational map is in the rational span of those two directions by the two-dimensional differential bound. The exact half sums exist, so the same parity argument as for s=1 gives the full integral group with basis A(t),A(−t). Their degree Gram is [[9,−6],[−6,9]]. This covers all rational twists achieving the two-direction classification. No translations occur since the origin is the only rational equivariant constant.

The program picard_second_twist.gp checks the identities on both curves. At t=27 the three rows A(t),A(−t),A(t)+A(−t) give six distinct positive roots, whose primitive integral scaling is recorded in picard_second_twist.log. The common difference in that orientation is negative. This example supplies two columns.
