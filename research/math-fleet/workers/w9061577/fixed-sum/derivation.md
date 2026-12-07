For indices a,b,c put X=2a+1, Y=2b+1 and Z=2c+1. Their sum S is odd. Write S=2s+1 and let u=(X+Y)/2, v=(Y+Z)/2 and w=(Z+X)/2. The identity
S³−(X³+Y³+Z³)=3(X+Y)(Y+Z)(Z+X) shows that P(a)+P(b)+P(c)=T is equivalent to u+v+w=2s+1 and uvw=P(s)−T, where P(s)=s(s+1)(2s+1)/6. The recovered indices are s−u,s−v,s−w in some order.
   
A nonzero product has a factor with magnitude at most its integer cube root. For each signed divisor u in that range, the remaining factors have sum 2s+1−u and product (P(s)−T)/u. An integer-square discriminant and matching parity are necessary and sufficient. Each tested plane is therefore exhaustive over all integer coordinates. The argument imposes no height bound on the individual pyramidal indices.

The script uses GNU factor in batches, multiplies back every factorization, verifies primality of each distinct reported factor using deterministic 64-bit Miller–Rabin, and checks every recovered triple in the original formula using integers. Results from this search are executable arithmetic receipts. A positive triple is sufficient for an immediate direct Lean proof of the official theorem.
