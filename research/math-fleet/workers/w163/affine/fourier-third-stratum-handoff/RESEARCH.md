# Sharp third rank stratum for half-density binary direction templates

Independent proposed research handoff, not an ownership claim or publisher intake. Exact root Erdos161.erdos_161.parts.i. Pinned owner checkpoint 22bedb058672aa97b68d3336f6d24745bdb1f6df (generation 12). The owner is pursuing shared-direction glue defects; this branch develops the separate extremal-rank question. Do not modify the live worker/control registry or submit a root proof based on this note. External originality has not been established.

Let A have half the points of its full affine span V=F2^m, N=2^m. A triple represents its direction 2-plane. Let W(A) be the binary span of four-face plane-indicator sums of all tetrahedra and E(A)=dim W(A). Write M,D for the missing direction planes and nonzero directions. The previous half-density extension theorem yields
E_m-E(A)=|M|-|D|, where E_m=(N-1)(N-2)/6-(N-1-m).
That earlier theorem follows by obtaining a strict-majority hyperplane slice by averaging after translating an A-point to zero, using full cocycle saturation in that slice and the arbitrary split extension. We use the prior rank identity; we do not assert it for general sparse shapes.

Theorem 1. Put F=2*1_A-1, S=supp Walsh(F), d=dim span S, h=2^(m-d). If d>=4, then
|M| <= (17/6)*3^(d-3)*h^2-h/2.
When D is nonempty, the same bound minus h holds for |M|-|D|.

Theorem 2 (sharp third stratum within half-density shapes). Suppose m>=4 and exclude flats and full-fiber inflations of the four-point affine simplex in F2^3. Put H=N/16. Then
E(A) >= E_m-(15H^2-3H)/2.
Equality holds exactly for full-fiber inflations of an eight-point set in F2^4 obtained from an affine hyperplane by removing one point and adding a point outside it. Equivalently for n=N/2, the minimum rank is (211/384)n^2-(45/16)n+4/3+m. This is not yet the global third rank minimum among all n-point sets of arbitrary affine-span dimension.

Proof.

1. Walsh support and quotient lifts. Balance excludes the zero character. A direction u is missing iff F(x+u)=-F(x) for all x, iff lambda(u)=1 for every lambda in S. A plane P is missing iff each coset has exactly two A-points (each has at most two if missing, mean two). Fourier inversion of the coset sum gives iff no support character vanishes identically on P. Quotient by the common kernel of S, of size h. In the d-dimensional quotient there is at most one anti-direction u* evaluating to one on every support character, since S spans. Let p be the missing quotient plane count and a=1 if the anti-direction exists, 0 otherwise. Then
|M|=h^2 p + a h(h-1)/2, |D|=a h.
Indeed, missing planes projecting with rank 2 have h^2 graph lifts; rank 1 must project to the unique anti-direction, with h(h-1)/2 lifts (choose a nonzero kernel line and an external lift modulo it); rank 0 never contributes.

2. Support seed and forced extra. If distinct a,b are in S, the convolution coefficient of F^2=1 at a+b vanishes. The two ordered summands for a,b are equal and nonzero, forcing another disjoint support pair c,c+a+b. The four characters are nonzero and distinct, so a,b,c are independent (c=a+b would force 0 into S). Extend them to a basis chosen from S. In these coordinates S contains S0={e1,...,ed,e1+e2+e3}. If d>=4, S cannot equal S0: e1+e4 has only the single unordered representation e1,e4, contradicting the same convolution cancellation. Choose another lambda. Let t count its coordinates in the first three and l the others. Then 0<=t<=3, 0<=l<=d-3, t+l>=2, (t,l)!=(3,0).

3. Exact row count. An ordered independent pair spanning a missing quotient plane has d nonzero two-bit rows r_i in R=F2^2 minus {0}. The triple sum of the first three must be nonzero, excluding six permutations of the three distinct symbols. The seed thus permits 21*3^(d-3) matrices before the rank-two condition. For j independent rows in R, let Z_j count zero sums, U_j count sums equal to a specified nonzero vector. Recurrence Z_0=1, Z_(j+1)=3^j-Z_j and Z_j+3U_j=3^j gives
Z_j=(3^j+3(-1)^j)/4, U_j=(3^j-(-1)^j)/4.
The exact number of seed-admissible matrices on which the extra lambda vanishes is
C=3^(d-t-l)Z_(t+l)-6*3^(d-3-l)Q_l,
where Q_l=Z_l for t=0,3 and U_l otherwise. The subtraction removes matrices whose first three rows are all distinct: for each of six permutations the selected first rows sum to zero exactly for t=0,3. Dividing by 3^(d-3) gives
C/3^(d-3)=21/4+B_t*(-1)^l/(4*3^l)
where B_t=63,-21,15,-21 for t=0,1,2,3. The admissibility restrictions imply the first negative correction occurs at l>=3,2,1,2 respectively. Hence it is >=-5/4, with equality exactly t=2,l=1. Thus C>=4*3^(d-3). The number of remaining rank-two matrices is divisible by six and at most 17*3^(d-3), which is 3 mod 6. Therefore
p <= (17*3^(d-3)-3)/6.
The lift formula gives Theorem 1. If d>=5 then |M|/N^2 <= 51/2048 (the bound decreases by factor 3/4 per extra dimension). By contrast (15H^2-3H)/(2N^2)=15/512-3/(32N)>=27/1024 for N>=32. Thus d>=5 is strictly below the proposed sharp loss.

4. Remaining dimensions. A singleton S means a hyperplane. Any other balanced S has the four-character seed and d>=3. If d=3, the quotient half-set has four points; if not affine independent it is a hyperplane and d=1. Thus d=3 is exactly the simplex-fiber stratum. Consider d=4. If an anti-direction exists, write F(x,z)=(-1)^z G(x) on F2^3 x F2. The unnormalized eight Walsh coefficients of G have squares summing to 64. If G has an even number of negatives, all coefficients are multiples of four (multiplying by a character preserves negative-count parity). Hence either a single magnitude 8 or four magnitude 4; the first gives d=1, the second d<=3 by the four-support cancellation argument. Thus G has odd negative count; every coefficient is 2 mod 4 and nonzero. Parseval forces one magnitude 6 and seven magnitude 2. A magnitude-six correlation means G differs from a signed character in exactly one input. This is precisely the 7+1 hyperplane perturbation in the theorem. Conversely that shape has full eight-character support {lambda:lambda(u*)=1}. A quotient plane is missing iff it contains u*: if not, a functional vanishing on the plane and taking value one on u* exists in that support. There are seven such planes. The lift formula gives loss 7H^2+H(H-1)/2-H=(15H^2-3H)/2.

5. Dimension four, no anti-direction. Encode masks as integers, S0={1,2,4,7,8}. Its unique anti-direction is 15, so the actual S contains an extra even-weight vector. Permuting the first three coordinates reduces it to x=3,9,15. For T=S0 union {x}, a unique unordered pair sum exists (1,1,7 respectively); hence T cannot be all of S. There is at least one more z outside T. Exact missing-plane counts for T union {z}, with z in increasing order outside T and 0:
x=3: z=5,6,9,10,11,12,13,14,15; p=3,3,4,4,4,4,5,5,4.
x=9: z=3,5,6,10,11,12,13,14,15; p=4,4,4,5,5,5,5,5,5.
x=15: z=3,5,6,9,10,11,12,13,14; p=4,4,4,5,5,5,5,5,5.
For a fully explicit table algorithm, enumerate 1<=u,v<=15, u!=v; retain iff for every s in T union {z}, parity(s & u) or parity(s & v) holds, then divide by six. The accompanying independent finite audit recomputes these counts. Thus p<=5, and since a=0, loss <=5H^2 <(15H^2-3H)/2 for all H>=1. This completes Theorem 2.

The quantitative loss fraction in Theorem 1 decreases exponentially in Fourier dimension, without bounds on coefficient sizes. The rank separation from the previous simplex stratum is (13H^2-3H)/2. A fixed-set random compatibility probability is 2^(-E(A)); these results sharpen its exponent for the half-density stratum only. Next step: compare the sharp bound to the arbitrary hyperplane rank recursion for sets spanning dimensions >=log2(n)+2, using small-doubling structure or stronger maximum cross-sum cuts. No conclusion on log R_3(k,k)/k^2.

Verification: local exact Python replay (two runs identical, exit 0) checked 13,010 balanced shapes, 12,974 full-span ranks, 2,237,260 tetrahedra, 649,620 row assignments, 7,564 uniform-bound instances, 3,800 high-rank comparisons, and all 27 second-extra table entries. Exact local source SHA256 be6911563666b7ca627886aaaf9bee57de7deca5a3aeea0ffd737e6996ba53b6; stdout SHA256 128b0c1687fe149950de137c064f95f21e2aa29b571f08e74abdec09c0883714. Local archived full exposition SHA256 04148d00cacd59cbab20a2e74066e6262cb4d0f714733891bcb4d74d823e02ba. The separate handoff audit has its own receipt and is not claimed byte-identical to that Python source. Stock Lean helpers remain candidates; local Lean unavailable. No official checker or root publication.

Background: Sanyal, Fourier Sparsity and Dimension, Theory of Computing 2019, DOI 10.4086/toc.2019.v015a011; Jauberty–Meaux, On the Cardinality of the Walsh Support of a Boolean Function, ePrint 2025/1651. The new note applies standard Fourier methods to plane count and rank loss; no external priority claim. Preserve W99 H1–H4 solved-elsewhere exclusions 1426878,1427141,1427223,1427281, signed historical 36645; W72 receipt checks separate; no change to W120.
