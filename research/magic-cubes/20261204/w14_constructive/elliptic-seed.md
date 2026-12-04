# Three moving strips on a Fermat elliptic parameter curve

Let d be any nonzero rational number whose class modulo rational cubes is nontrivial. Put K=Q(u) and L=K(s) with s³=(u³−1)/d. The generic pair (u/s,1/s) has constant cube difference d. Take its multiples with any one of the following three signed index lists on the Fermat cubic, with flex at infinity as origin.

* (−8,1,2)
* (9,1,−3)
* (1,4,16)

Write the three resulting pairs as two columns. If a third column of rational functions on this same elliptic parameter curve completes the additive cube identities, it cannot have a specialization at which the nine roots are finite, positive and pairwise distinct over the reals. The cube class d=1 has no nondegenerate rational specialization of the seed by Fermat's last theorem for exponent three. In particular no rational-function construction on one of these canonical parameter curves furnishes a positive rational square, for any seed gap. The theorem permits arbitrary group indices on the *opposite* axes and arbitrary degrees for the third-column functions. It does not classify isolated rational points on the completion variety or sections over further covers.

Multiplying all roots by s gives the two normalized columns Lᵢ,Uᵢ over K from the signed multiples of (u,−1) on the curve of gap u³−1. At a real specialization s may be negative. Positivity in the statement therefore requires all nine normalized roots to have the same sign. The exclusion below uses only that common-sign and distinctness requirement.

## Constant twists and inertia

Select row positions i,j, put D=Lⱼ³−Lᵢ³, and write E_D for Y²=X³−432D². Set g=(u³−1)/d. The goal is to prove that E_D(L)=E_D(K) for one selected pair in each case.

First consider the two curves E_{Dgᵉ} over K, for e=1,2. Write F=D(u³−1)ᵉ in the equivalent cube class c a(u)b(u)², where the polynomials a,b are monic, squarefree and coprime. Let H be the smooth projective normalization of w³=F. The curve is geometrically connected in each case. A rational section of infinite order on E_{F/dᵉ} induces a nonconstant rational map

    H → E_{1/dᵉ},
    (u,w) ↦ (X(u)/w², Y(u)/w³)

where the equation for E_{1/dᵉ} is y²=x³−432/d^(2e). If the map were constant, deck rotation would fix its value under the nonidentity order-three endomorphism, whose fixed subgroup is finite. The nonconstant map induces a surjective Q-homomorphism Jac(H)→E_{1/dᵉ}.

On the principal pair of each of the three families, H has good reduction away from 2,3,7. The exact c and the two polynomial degrees and discriminants of the joint support a b are in elliptic_seed_rank.log. Both normalizations are tame away from these primes. The coefficients of the monic branch polynomials are integral there, their union has unit discriminant, and c is a unit. The branch points are étale and disjoint over the residue field. Étale locally at a branch section the equation is a cubic root of a parameter to exponent one or two times a unit. Its normalization is smooth in either case. Away from the branch sections the cover is étale, including at infinity because the total degree of a b² is divisible by three and the leading coefficient is a unit. This gives smooth proper reduction.

Now let q outside {2,3,7} divide the cube-free class of d. On the ℓ-adic Tate module of Jac(H), ℓ≠q, inertia at q acts trivially by good reduction. It acts nontrivially and without invariants on the Tate module of E_{1/dᵉ}. Indeed the constant curve E₁ has good reduction, µ₃ is unramified at q, and the isomorphism to E₁ is given by scaling with a cube root of dᵉ. That Kummer extension has ramification index three at q. A generator of its inertia acts through a primitive order-three elliptic automorphism, satisfying T²+T+1=0 on the Tate module. The surjective homomorphism above would make a ramified Tate module a quotient of an unramified one, which is impossible. Thus both twists have rational rank zero.

It remains to take d from the 27 classes 2ᵃ3ᵇ7ᶜ, 0≤a,b,c≤2. A sign is a rational cube. For these classes write c'=c/dᵉ and take the smooth cover z³=c'a b². A nonconstant rational section would give an elliptic quotient E₁ of its Jacobian. At a split prime p≡1 mod 3 of good reduction, the ordinary trace t of E₁ would then be a root modulo p of the Cartier characteristic polynomial. This follows by first taking the degree-two Weil polynomial factor over the integers and then reducing modulo p, so inseparability of an individual reduced map poses no difficulty.

For k=1,2 a regular differential basis of the k-th character space is u^j b^floor(2k/3) du/zᵏ for 0≤j<h, where h=ceil(k deg(ab²)/3)−1−floor(2k/3)deg(b). The exponents at finite branch points and infinity give these bounds, and their sum is the genus from Riemann–Hurwitz. In one-based indices r,t the Cartier matrix entry is the coefficient of u^(pr−t) in

    (c')^(k(p−1)/3) a^(k(p−1)/3) b^(((2k) mod 3)(p−1)/3).

Here Frobenius extraction in the k=2 block pulls back one full p-th power of b. The group-law computations use the two small basis sections from the previous records. The log gives a good prime for each vanishing, and the code checks the complete list of remaining classes. The following entries give d classes for which the indicated computation did not give zero.

| Family | Selected row positions | e=1 | e=2 |
|---|---|---|---|
| (−8,1,2) | (2,3) | 1 | 7 |
| (9,1,−3) | (2,3) | 1 | none |
| (1,4,16) | (1,2) | 1 | none |
| (−8,1,2), d=7 only | (1,2) | none at p=31 | none at p=31 |

## Descent of actual points

Put k=Q(ω), with ω a primitive cube root of unity. For each of these j=0 twists, rank zero over Q(u) implies rank zero over k(u). Indeed the plus part of complex conjugation is the rational part, and multiplication by the CM endomorphism 1+2ω sends the minus part to the plus part and is an isogeny. This argument works after tensoring the group with Q.

Over k(u,s) the order-three deck transformation σ(s)=ωs commutes with the CM action. Over Q(ω) its rationalized point space decomposes into three eigenspaces. The eigencomponents of characters e=1,2 are the rationalized point spaces of E_{Dgᵉ}(k(u)). The isomorphism comes from multiplying X by s^(-2e) and Y by s^(-3e). A point mapping to the relevant eigenspace satisfies the corresponding descent equations. After tensoring, one can clear denominators in the cyclic character projectors; any torsion error in a character equation can also be killed by multiplication. Consequently the rank-zero calculations above imply that σT−T is torsion for every actual point T of E_D(k(u,s)).

At u=1, the base-changed cover s³=g is totally ramified in characteristic zero, while E_D has good reduction after a scaling already defined over k(u). Indeed the polynomial support of the cube-free model of D is coprime to u³−1 for each selected pair, including the alternate pair for d=7. Inertia fixes the residue of T at that place, so σT−T reduces to the identity. The formal group over this characteristic-zero valuation ring is torsion-free. Therefore σT=T exactly. Descent and complex conjugation imply E_D(L)=E_D(K), including all possible division points and all torsion. The known full generic basis for the selected group is P=(Lⱼ,−Lᵢ) and Q=(Uⱼ,−Uᵢ) in signed Fermat coordinates.

## The remaining cube root

Suppose the two descending entries are given by (zⱼ,−zᵢ)=mP+nQ, and k is the remaining row. Put F=zᵢ³+Lₖ³−Lᵢ³. A zero F cannot give a positive specialization. If F is a cube in L, every base valuation of F outside u³=1 is divisible by three, since L/K is unramified there, including at infinity. Equivalently, over Q(ω)(u), the Kummer eigenspaces show that F=gʲh³ for j∈{0,1,2} and h∈Q(ω)(u). Indeed the cube root, if present, is an eigenvector for the deck group and its eigenvectors in the cubic field are the three lines K(ω)sʲ. Either description suffices at all primes with the Gauss unit reduction of u³−1.

The height proof in global_after6/six_rational_radicals.md applies allowing three exceptional geometric u-places in place of two. This increases the upper bound on H(w) by 9, since the exceptional-point count on the comparison cover of degree h increases by at most h and H(w)=9 deg(S)/h. Thus for the principal pairs of the first two families the norm caps become floor(5046/9)=560 and floor(5859/27)=217. For the alternate pair of the first family the cap is floor(5046/189)=26.

For the (1,4) pair of the third family use highrank_after6/rational-cube-radical.md. Its comparison cover has degree nine; allowing the third bad place increases the bound on deg(q) by at most nine, from 16839 to 16848. Here deg(q)=135(m²+n²), giving the same cap 124. This unused extra place is accounted for independently of whether it coincides with any flex preimage.

For every signed coefficient pair with 1<m²+n² within these bounds, the formal-series verifier recovers a simple finite zero of F modulo a prime at u with u³≠1. The data consist of the three applicable old signed-family tables, the old (1,4) mixed table, and forty one-coordinate indices for that latter pair. The prime-adic computation takes place on the good generic reductions, where the smooth elliptic group law and finite affine final coordinates commute with reduction. A center with u³≠1 is outside the reductions of all three possible branch points. For F=gʲh³ the primitive Gauss reduction must therefore have order divisible by three at that center. Its observed order one is a contradiction. Equivalently, the divisor reduction lemma in global_after6/six_rational_radicals.md supplies a characteristic-zero place of order nonzero modulo three in the same residue disk. The certificates cover 1,752, 668, 84 and 380 indices, respectively. Norm zero is the point at infinity. For norm one the positive generators give the old columns, and negation exchanges and negates the two unsigned roots, opposite to the common sign of the other six. This proves the assertion.

To reproduce the new checks from this directory using the archived PARI runtime, run

    export LD_LIBRARY_PATH=../elliptic/runtime/usr/lib/x86_64-linux-gnu
    ../elliptic/runtime/usr/bin/gp -fq -s 256M elliptic_seed_rank.gp
    ../elliptic/runtime/usr/bin/gp -fq -s 256M elliptic_seed_branches.gp

The prior proof packages identify and prove saturation of the base-field generators. The present proof establishes integral descent over the cubic parameter extension separately.
