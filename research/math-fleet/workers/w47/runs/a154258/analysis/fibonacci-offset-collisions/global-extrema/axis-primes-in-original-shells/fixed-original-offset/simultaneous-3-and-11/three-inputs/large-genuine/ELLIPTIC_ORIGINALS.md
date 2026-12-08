# Elliptic certificates for positive residuals

Every elliptic certificate supplies integers a,b,x,y,q for the proposed prime n. The verifier checks the discriminant is a unit, the affine point lies on the curve, the predecessor q is already proved prime and below n, and the scalar q annihilates this point. It enforces q>(floor(sqrt(floor(sqrt(n))))+2)², a slightly stronger integer form of the Goldwasser–Kilian threshold. At any prime divisor l of n, the affine point remains nonzero of order q, while Hasse gives at most (sqrt(l)+1)² points. Thus l>sqrt(n). This proves primality. The finite witness and exclusion checks are the same as for the earlier two-sided certificates.

Construction uses integral reduction of binary quadratic forms for the thirteen class-number-one discriminants. If 4n=u²+dv², candidate orders obtained from the CM traces are partially factored. The constructor tries curve twists and affine scalar multiplication. CM identities and probable-prime screens serve only the search. The verifier checks actual curve arithmetic, using a separate right-to-left Jacobian implementation with gcd tests on nonzero branch differences. This is the same independent verification method used in W47's earlier ecpp-uniform-23-24/verify_compact_ecpp.py archive. The arithmetic and the Hasse bound suffice for every accepted certificate.

Reference: Andrew Sutherland, MIT 18.783, Lecture 11, theorem on elliptic-curve primality certificates, https://math.mit.edu/classes/18.783/2022/LectureSlides11.pdf .

Replay an elliptic packet using `node verify-elliptic-originals.cjs packet.json`. A native PARI primecert replay on separately pinned candidates is tracked independently.
