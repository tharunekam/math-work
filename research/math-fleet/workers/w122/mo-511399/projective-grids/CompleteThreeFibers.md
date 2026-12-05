# Complete integral inputs on three constructed cubics

For each coefficient triple the table gives **every** positive integer x for which (1+ax)(1+bx)(1+cx) is a square.

| a,b,c | All positive x | Admissible square-class triples | Nonsplit orbit pairs | Maximum exponent checked |
|---|---|---:|---:|---:|
| 3,143,1477 | 9,73,120,469 | 14 | 828 | 51 |
| 1,4,1961 | 6,14,489,22325 | 8 | 263 | 78 |
| 1,6,59149 | 1,59,9857 | 6 | 300 | 108 |

The first row completes the outstanding four-input model among the 84 original charts. Earlier unrestricted classifications account for the other 83 and all eleven original five-input charts. The second row arose in the 20,647-model projective family and the third in the polynomial twin construction. Neither belongs to the original 84 four-input models.

Write 1+ax=sA², 1+bx=tB² and 1+cx=wC² with positive squarefree parts. The squarefree kernel of st equals w. Every prime in s divides (b-a)(c-a) and is coprime to a, with analogous constraints for t and w. Enumerate the resulting divisors, then discard only classes for which some modulus has no simultaneous solution. The verifier tests each modulus on the same residue x across the three factors.

For a pair of coefficients a<b set H=2abx+a+b and k=b-a. The identity H²−k²=4ab(1+ax)(1+bx) gives H²−dV²=k² with d the squarefree kernel of abst. When any pair has d=1, enumerating the positive factor pairs (H−V,H+V) of k² and checking the original factors exhausts that class. This occurs in one class on (1,4,1961). In every other class the fields from pairs (a,b),(a,c) are distinct, since equal square classes would make the remaining pair split.

Let ε=P+Q√d be the least positive unit greater than one of norm +1 in ℤ[√d]. All positive solutions arise as Z=H+V√d=S ε^n, n≥0, with k≤S<kε. Their representatives have k≤H<kP, including (k,0). The producer enumerates every such representative by the generalized Pell convergent algorithm in WidePellCompleteness.md. In the independent JavaScript recurrence, put g=gcd(H,V), m=(k/g)², H/g=mA+zC, C=V/g. Then gcd(C,m)=1, z²≡d mod m, and A/C approximates (√d−z)/m with error 1/[C²(H/(gC)+√d)]<1/(2C²). It is a regular continued-fraction convergent. The program enumerates all g dividing k and all modular roots via prime-power lifting and CRT. Each candidate is checked exactly. The negative denominator in a complete quotient is rounded toward minus infinity. The quotient-sign shortcut is the standard complete-quotient norm identity: if h_j/l_j is a convergent and Q_{j+1} its next complete denominator, then (mh_j+zl_j)²−d l_j²=(-1)^{j+1}m Q_{j+1}. This follows by induction using the convergent recurrences.

Write k₁=b−a, k₂=c−a, H₁=2abx+a+b, H₂=2acx+a+c and Zᵢ=Hᵢ+√(Hᵢ²−kᵢ²). Set N=2a(c−b)+b(c−a). Both cH₁>bH₂ and ck₁<bk₂ hold, giving cZ₁>bZ₂. Since 0<2Hᵢ−Zᵢ≤kᵢ, we have cZ₁−bZ₂<N for x>0. Also cH₁<2bH₂, hence cZ₁<4bZ₂. With Zᵢ=Sᵢ εᵢ^{nᵢ}, this yields

    0 < Λ = (cS₁)/(bS₂) ε₁^{n₁} ε₂^{−n₂} − 1
          < min(4N ε₁^{−n₁}, N ε₂^{−n₂}).

For an explicit initial bound, let H be the greatest of a,b,c,N, both unit real parts Pᵢ, both kᵢ² and the real parts of all representatives on both sides. Set L=256(bitlength(H)+1), C=10^18 L³, M=C². Matveev's explicit positive-real bound as cited in EffectiveSquareReplacements.md applies in degree at most four with Aᵢ=L. Indeed εᵢ<2H and all conjugates of each Sᵢ have absolute value at most 2H. The third input (cS₁)/(bS₂)=cS₁ conjugate(S₂)/(bk₂²) has an algebraic integer numerator of conjugate size at most 4H³ and a rational denominator at most H². Thus L dominates the required degree-scaled heights and logarithms. Zero exponents are omitted from the linear form. The all-zero case only needs direct testing. The standard explicit coefficient for three logarithms and degree four is below 10^15. Since each unit exceeds 2 and log(4N)<L, comparison with the displayed upper bound gives B=max(n₁,n₂)<M: at and above C² the linear function B log 2 dominates L+10^15 L³(1+log B).

Put τ=log ε₁/log ε₂ and μ=log(cS₁/(bS₂))/log ε₂. Since log ε₂>1, any solution has |n₁τ−n₂+μ|<4N ε₁^{−n₁}. For each orbit pair the certificate gives integers p,q,r,K with q>0, |qμ−r|<1/2, and

    |qμ−r|−M |qτ−p| > 1/1000,       P₁^K > 4000 N q.

The nearest-integer triangle inequality then gives n₁<K. The program also checks the endpoint K. Every remaining integer candidate is tested against the original three factors.

Run `node complete-three-fibers.mjs` with no external packages. The program recomputes all 1,391 rational-approximation certificates with exact BigInt arithmetic and 1,024-bit outward-rounded logarithms. A second implementation uses eight interval square roots, an alternating Taylor series, and 1,056-bit outward rounding to verify every gap. Two independent updates of the Pell coordinates replay the integral candidates. A separate Python producer using the repository's Pell implementation reproduced every class count, orbit count, maximum exponent, and input in the table. Pass `--certificates` to output the individual rational witnesses recomputed from the source. The certificates cover all positive x on these fixed curves. The global six-input question remains open.
