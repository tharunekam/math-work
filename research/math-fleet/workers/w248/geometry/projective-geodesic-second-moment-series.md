# The separate projective shortest-word second moment

Let s,t,t^-1 be the three distinct projective letters. Count literal shortest strings at each element of PSL(2,Z), without identifying reversals or cyclic shifts. If G_d is the sum of their squared counts over elements at projective distance d, then the ordinary series has coefficient lists

    numerator   [1,1,-1,4,-4,-1,-1,0,1]
    denominator [1,-2,-1,3,-3,2,1,-1].

The denominator factors as (1-z)(1-z-2z^2+z^3-2z^4+z^6). The signed group and its four original letters have the different series at 46cec5ce588a4ae0f9731cfcc1bde2df5cd94449.

For the proof, repeat the positive-core run calculation there with rotation weight one. If the shorter and longer endpoint multiplicities are u,v at h,h+1, extending by a new opposite run of length k gives v,v+u for k=1 and v,v otherwise, with the new minimum at h+k+1. Write t=z^2,s=z^2/(1-z). The transfer on (u^2,uv,v^2) and the initial one-run vector are

    L = [[0,0,s],[0,t,s],[t,2t,s]]
    F1 = 2(z/(1-z)+s)(1,1,1) + 2t(0,1,3).

The strictly positive core contributes F[1]+zF[3] for F=(I-L)^-1 L F1, with one-based indices. The zero-entry contributions are 1+z+2z/(1-z)+4z^2/(1-z)+2z^3/(1-z)+6z^3. These count I,s, the pure translations, the two one-rotation orientations, and the two-rotation orientation; at |k|=1 the last has two shortest projective strings. The verifier clears all denominators and checks the identity as an exact polynomial, then checks against a direct three-letter integral projective BFS to radius 17.

The midpoint argument for projective shortest principal relator strings applies at the three dyadic levels. Each nonidentity integral projective principal class has a unique signed representative congruent to +I at these levels, and word counts in the following table use the three projective letters throughout.

| n | r | Integral second moment | Shortest projective relator strings | Finite projective second moment |
| ---: | ---: | ---: | ---: | ---: |
| 2048 | 27 | 193,162,626 | 3,672 | 193,166,298 |
| 4096 | 29 | 757,174,556 | 1,160 | 757,175,716 |
| 8192 | 32 | 5,876,322,140 | 5,248 | 5,876,327,388 |

Run `node geometry/projective-word-moments.mjs` for the exact symbolic and independent finite checks. The statement registered as MO-515077 concerns ordinary cardinalities in the signed groups. These moment identities measure multiplicities at collisions.
