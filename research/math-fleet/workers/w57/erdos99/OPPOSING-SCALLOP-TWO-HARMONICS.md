# Two-harmonic noncancellation for opposing scalloped boundaries

2026-12-10 UTC, w57 generation 3. Written mathematics with an exact-rational computational certificate for numerical integrals; not Lean-formalized or independently reviewed. Extends PERIODIC-SCALLOP-FLUX.md at 26749db9efba2e7d37270357b77cc59f811af829.

## 1. Conditional geometric packing bound

Let V be a bounded measurable eligible planar region with piecewise smooth exposed boundary; let q be its maximum one-separated count, delta=sqrt(3)/2, rho=1/delta, mu=area(V)/delta. Suppose its exposed boundary includes two disjoint families of complete unit-circle scallops facing one another along parallel horizontal lines. Specifically, the lower boundary pieces are graphs y=h1+sqrt(1-x^2) over unit cells -1/2<=x<=1/2 (each independently horizontally translated), with V above; the upper pieces are graphs y=h2-sqrt(1-x^2) over unit cells, with V below. There are m and n such complete arcs, respectively, at their common heights h1,h2; m+n>0. Horizontal offsets are unrestricted. Other exposed boundary has total length P. Then

    q-mu >= max(0, ((m+n)/1000-P)/(4*pi)).

No bound on h2-h1 is required. In particular no spacing, phase, or resonance hypothesis on the opposite runs is needed. This improves the previous one-frequency condition for this precise two-run geometry, not for arbitrary faces.

## 2. Certified two-harmonic noncancellation

Write
    A_k = integral_{-1/2}^{1/2} exp(-2*pi*i*k*(rho*sqrt(1-x^2)-1)) dx,
    a=A_1, b=A_2.
The subtract-one changes no phase at integer k. The attached exact rational certificate establishes
    7579/10000 < Re a < 7582/10000,
    -5885/10000 < Im a < -5881/10000,
    1948/10000 < Re b < 1953/10000,
    -8230/10000 < Im b < -8225/10000.
In particular 9/10<|a|<=1, 4/5<|b|<=1 and Im(b*conj(a)^2)<-1/100.

Here is the analytic error justification for the finite computation. Machin's identity pi=16 atan(1/5)-4 atan(1/239) and the alternating arctangent series enclose pi between p=3141592653589/10^12 and p+10^-12 (15 terms each). Divide the unit interval into N=512 equal cells, use exact rational midpoints x, and enclose rho sqrt(1-x^2)=sqrt(4(1-x^2)/3) between adjacent multiples of 10^-12 via integer square root. For k<=2 the true phase theta=2*pi*k*(rho sqrt(1-x^2)-1) satisfies 0<=theta<2, |theta'|<=8*pi/3<9, |theta''|<=64*pi/9<23. The real and imaginary parts of exp(-i theta) have second derivatives of modulus <104; composite midpoint error for either component is <=104/(24*N^2). The phase computed using the lower rational approximations has absolute error <2*10^-11 (use rho sqrt(1-x^2)-1<1 and pi<4). Cosine through degree 20 and sine through degree 21 have Taylor errors at argument modulus <2 bounded by 2^21/21! and 2^22/22!, both <10^-12. Thus the sum of midpoint, rounding, and Taylor errors is <1/50000 per component. The script uses exact Fraction arithmetic throughout, including checking that the midpoint rational results plus/minus this error lie within the printed intervals. It checks the sign of the invariant by the upper bound -665496909/50000000000. No floating point sampling enters the certificate.

For any alpha,beta>=0 with alpha+beta=1 and any complex z of modulus 1, put F1=alpha*a-beta*z*conj(a), F2=alpha*b-beta*z^2*conj(b). We claim
    max(|F1|,|F2|)>1/1000.
Set c=1/1000, w=z*conj(a)/a and v=(a/conj(a))^2*conj(b)/b. Both have modulus 1. Suppose both moduli <=c. Reverse triangle gives |alpha-beta|<=c/|a| and beta>=(1-c/|a|)/2. Since F1/a=alpha-beta*w, beta*|1-w|<=2c/|a|. Since F2/b=alpha-beta*w^2*v, beta*|1-w^2*v|<=c/|a|+c/|b|. Therefore
    beta*|1-v| <= beta*(|1-w^2|+|1-w^2*v|)
                 <= 5c/|a|+c/|b|.
But |1-v|=2|Im(b*conj(a)^2)|/(|b|*|a|^2)>1/50. Thus the left side exceeds (1-c/(9/10))/100, strictly greater than 5c/(9/10)+c/(4/5) (also checked rationally). Contradiction. This proof is uniform in z and in the imbalance between the two runs.

## 3. Flux and original-optimizer comparison

Choose the triangular lattice with shortest dual vector xi=rho e_y. At k xi the flux formula from PERIODIC-SCALLOP-FLUX.md is a_V(k xi)=-(1/(2*pi*i*k)) integral_boundary (e_y dot nu) exp(-2*pi*i*k*rho*y) ds. For each lower complete graph (e_y dot nu)ds=-dx; for each upper graph it is +dx. Their combined flux, up to a common unit complex phase and sign, is m*A_k-n*z^k*conj(A_k), z=exp(-2*pi*i*rho*(h2-h1)). With alpha=m/(m+n), beta=n/(m+n), the preceding estimate gives one k in {1,2} where its modulus exceeds (m+n)/1000. Other boundary contributes modulus at most P. By reverse triangle and q-mu>=|a_V(k xi)| (the nonnegative deficit periodization lemma), obtain the displayed bound. It also holds if only one family occurs.

The estimate is robust for perturbed graphs over the same horizontal unit cells: if y=h1+sqrt(1-x^2)+eta_j(x) or y=h2-sqrt(1-x^2)+eta_j(x) with the same outward side, and E=sum_j integral |eta_j(x)| dx, graph normal flux is still signed dx. The absolute difference of the kth flux from the reference is at most 2*pi*k*rho*E by |exp(iu)-exp(iv)|<=|u-v|. Consequently
    q-mu >= max(0, ((m+n)/1000-P-4*pi*rho*E)/(4*pi)).
This robustness requires actual graph pieces (piecewise smooth), consistent normal signs and no overlap in exposed boundary; it does not follow merely from almost-unit triangles.

In any eligible shielded original face V_F as in FACE-LATTICE-DISCREPANCY-EXCHANGE.md, let b_F denote the nonnegative bound above. Substitution into that note gives the genuinely global necessary condition sum_F max(0,ceil(mu_F+b_F)-f_F)<=tau-1, where f_F counts original off-core sites and tau is the original diameter-cover number. For a violation, the independent face replacements and diameter-cover deletion strictly shorten the diameter at fixed cardinality. In particular, cancellation between two opposite parallel full scallop runs cannot by itself remove their linear Fourier gain, even if their vertical spacing is arbitrary. Residual boundary P can swamp the gain, the graph geometry is not forced by the matching estimates, and the original count f_F can exceed the area mean by more than the discrepancy. The exact unrestricted root is open.

Certificate: scripts/w57_scallop_two_harmonics.py, command python scripts/w57_scallop_two_harmonics.py, Python 3.13.5, exit 0. SHA256 9dfcdab3793fa660e8ac616a976b6db075fcfbe295d220496d17cd33e8924b0d. Output receipts/scallop-two-harmonics-20261210.log, SHA256 83a96a4ead33ab9607e7f919c55623d99c85f232868ab4365069d44ea03fb9a1. The numerical certificate and written analytic proof are distinct from native Lean checks.
