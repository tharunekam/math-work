# Grouped central-sum masks: primitive balanced construction at strong exponential sparsity, and intrinsic energy obstruction

RESEARCH ONLY. This is a different family from the full variable-square masks in DIVISOR-AVERAGED-ENERGY.md. Here ambient density can be exponentially below its threshold, because we compute the exact intrinsic energy of a coupled slice, rather than use the energy of its full Cartesian square ambient. The exact balanced root remains open.

## 1. Exact central-slice cardinality and additive energy

For q>=2, group length ell>=2 and integer h=floor(ell(q-1)/2), let S be the subset of {0,...,q-1}^ell with coordinate sum h. Set C=S+iS, a Gaussian word group. Write s=|S| and e=|{(x,y,u,v) in S^4:x-y=u-v}|. Then U0=|C|=s^2 and E0=E(C)=e^2 by independence of the real/imaginary parts.

The exact recurrences used by both implementations are coefficient extraction from
    s = [X^h](1+X+...+X^(q-1))^ell,
    e = [X^h Y^h Z^h] H(X,Y,Z)^ell,
    H=sum_{0<=a,b,c<q, 0<=c-a+b<q} X^a Y^b Z^c.
Indeed the fourth coordinate is c-a+b, and its sum is h+h-h=h. Thus the three-dimensional recurrence counts actual additive quadruples of the slice, not all formal difference words or a necessary condition on distances. The Python NumPy object-integer and JS BigInt implementations are independent. Exact certificates:

q=4, ell=14, h=21:
  s=25288120, e=124173894304147387128
  U0=639489013134400, E0=15419156026657566911724105960789500088384
  U0^3=261516600532675663906457510716818755584000000
  2^ell E0=252627452340757576281687752061575169448083456
  U0^3/(2^ell E0)>1.
The ambient density of one group is U0/4^28, its negative log per slot is approximately 0.337468.

q=5, ell=11, h=22:
  s=4091495, e=1457160604017383695
  U0=16740331335025, E0=2123317025900306487012205752851853025
  U0^3=4691288577169888622241232124663128140625
  2^ell E0=4348553269043827685400997381840594995200
  U0^3/(2^ell E0)>1.
The ambient negative log density per slot is approximately 0.450799. The preceding full-ambient energy estimate cannot treat such exponential sparsity.

## 2. Intrinsic energy theorem for arbitrarily coupled masks of the grouped slice

Take r groups, b=ell*r, W=C^r. Choose distinct Gaussian affine poles g_j=1+lambda_j T as in the preceding decoder, with T in a sufficiently high exact polynomial decoding regime. For any two words in W their difference d has zero Gaussian sum in each group. Hence F_d(0)=sum_j d_j=0 and F_d(X)/X is a Gaussian integral polynomial of degree <=b-2. This is also the normalized physical difference after subtracting the common coordinate sum and dividing by T.

At a fixed actual norm label, exact decoding of this quotient polynomial implies at most 2^(b-2) possible monic factor shapes, by conjugate-root multiplicity allocation. As before each shape corresponds to one primitive Gaussian projective line, with all integral words on it scalar multiples c p of one primitive vector. Since there is some nonzero digit, N(c)<=2(q-1)^2; for a fixed label N(c) is fixed. At most 8q Gaussian integers have that norm: the real part has at most 4q-3 possible integer values (|Re c|<=2(q-1)), and the imaginary part at most two for each. Thus an actual label has at most 8q*2^(b-2) difference words, independently of r, physical height, and mask density except through b. No assumption of a unit digit.

For arbitrary disjoint masks A,B of sizes a,c in W, the energy of actual difference multiplicities is at most E(W)=E0^r, because multiplicities are bounded by the ambient slice multiplicities. All actual mixed edges are included here, unlike the support>=2 proof for full squares; nonzero slice differences automatically have at least two active slots. Applying Cauchy first in each label and then across labels gives
    K >= a^2 c^2 / (8q * 2^(b-2) E0^r).
For balanced masks n=delta*U0^r,
    K/n >= delta^3/(2q) * (U0^3/(2^ell E0))^r.
Therefore the two exact parameter pairs in section 1 exclude every fixed positive density inside the slice and also internal thinning delta>=exp(-beta*r), for beta<log(U0^3/(2^ell E0))/3. These are exponentially vanishing densities relative to the original Cartesian ambient, much smaller than the earlier thresholds. No estimate about arbitrary masks of the same ambient density is implied. This remains a high-evaluation obstruction; scalar exceptions at compact evaluations are tested separately below. The proof does not establish any lower bound for arbitrary planar sets.

## 3. Positive primitive balanced correlated construction for q=4, ell=14

Choose slopes lambda_j=1+i*j (1<=j<=b). Take T as in the private-prime CRT construction, with pairwise coprime Q_j=N(g_j), arbitrarily separated active split-prime blocks and growing weighted mass. The normalized physical word is
    z(a)=(F_a(T)-r*h*(1+i))/T,
since each word has fixed sum r*h*(1+i). It is a Gaussian integer and injective on W at sufficiently large T. Its radius /sqrt(P) tends to zero (indeed O(T^-2) at fixed r), where P=product Q_j.

Color by parity of the real digit sum at positions 1,3,...,13 in each group. Reflect the real coordinates in the first group by x->3-x. This preserves its central sum 21 and changes the parity because there are seven selected positions. It is a bijection interchanging colors. Thus exactly n=U0^r/2 points per color without any deletion.

For every adjacent slot pair j,k within any group, construct words differing by the transfer e_j-e_k of one real unit. Choose the two local real entries 1,2 and interchange them; the other 12 entries can be six 1s and six 2s to complete sum 21. All imaginary entries are identical between the words and may be any central slice. The transfer changes color because adjacent slots have opposite selected status. The normalized physical difference is
    (w_j-w_k)/T = (lambda_k-lambda_j) product_{l!=j,k} g_l.
Since adjacent slopes differ by i, its squared distance is exactly P/(Q_j Q_k). All such labels are genuinely attained across the complete balanced masks. Their gcd is one: every slot is incident to an adjacent edge, and every rational prime dividing P divides only its own Q_j. A prime outside P divides none of these labels. For every selected prime its own incident edge witnesses nondivisibility and an edge avoiding that slot witnesses divisibility, since each group has 14 slots. These are pair-dependent divisors and actual active prime mass, not inactive padding. This family is well outside a common binary sign cube and has very small ambient density; nevertheless section 2 proves that it cannot yield the required little-o at exact decoder heights.

## 4. Complete finite mixed-palette experiments

Eight smaller group-slice masks were enumerated at the first admissible compact T<=120 and at a certified high T. In each case take the same real alternating-slot parity rule and trim the larger color lexicographically (the q4,ell14 asymptotic family needs no trimming). Accept only pairwise coprime Q_j, local norm >8(q-1)^2, disjoint balanced points, and T^2*R^2<P for normalized radius R. At high T use M=(2b)! product_{j=1}^b(1+j^2); choose T the first positive multiple of M exceeding 1+2C^2, where C=2(q-1) sum_j product_{k!=j}(2+k) bounds the coefficient l1 norm of every F_d and its quotient by X. This ensures exact polynomial decoding; the high count is still computed from actual physical points. Both implementations enumerate every mixed pair in each direction, not just within-group pairs, compute primitive gcd, both maximum pinned multiplicities and full palette digest. All 16 configurations have gcd one and satisfy the stronger normalized radius condition. Exact counts (q,ell,r,n,K_low,K_high):
    (3,3,1,21,58,58)
    (3,3,2,1176,23995,23996)
    (3,4,1,152,1271,1292)
    (3,5,1,1224,26521,26552)
    (4,2,2,128,426,426)
    (4,2,3,2048,21937,21937)
    (4,4,1,880,9722,9728)
    (5,3,1,152,620,628)
15,825,778 mixed edges per implementation, both orientations checked. The best finite compact effects are real extra scalar mergers, but no root-scale saving. The high q4 ell14 and q5 ell11 exact coefficients above are energy certificates, not enumerated full-distance palettes for those enormous masks. The distinction matters.

Same-worker proof review: checked the fourth-coordinate constraint, exact factorization into real and imaginary energy, quotient degree and scalar phase count, actual Cauchy energy and density exponent, balanced reflection, and every adjacent transfer witness. No external review. The two integer growth inequalities are staged in Lean as numerical interfaces, not a formalized proof of the recurrence or analytic theorem. The exact high evaluation hypotheses are essential. No root acceptance, no filing.
