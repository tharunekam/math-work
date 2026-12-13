# Exceptional even upper band: two multiplicity groups (G26)

## Theorem and scope
For sufficiently large even d there is no simple d-regular C4-free graph of order N=d^2+d/2+1 having exactly six distinct adjacency eigenvalues and at most two distinct nonprincipal multiplicities. Combined with the earlier two_multiplicity_moments.md (x!=1) and the prior <=5 eigenvalue exclusion, this treats both nearest bands for all sufficiently large d under the two-multiplicity hypothesis. This is a spectral-family theorem, not the unrestricted Ramsey root. The j=1 exceptional fixed-offset band is not covered by this new proof.

Use the actual connected regular graph inputs in two_multiplicity_moments.md: H=N-1=d^2+d/2, principal d simple, remaining eigenvalues O(sqrt(d)), centered energy E=d(d-1)(s+d)=O(d^3), s=N-d^2=d/2+1, fourth excess F=sum_nonprincipal lambda^4-H*d^2=d(d-1)(s-d)=d(d-1)(1-d/2). The exact triangle bound is 0<=tr A^3<=Nd. Every eigenvalue lies in a Galois-stable multiplicity group. A single group of five distinct roots is impossible because its multiplicity H/5>d would divide d by the integral trace. Let two groups have sizes p,q with p+q=5, multiplicities m,k, first moments t,v and second moments u,w, all integers. Then mp+kq=H, mt+kv=-d, mu+kw=Nd-d^2.

## 1. New exceptional modular ledger
Put Delta=qt-pv, Gamma=qu-pw. The previous elimination identity reads
 H[Delta(qd-w)+Gamma*v]=qd[(d-1)Delta-Gamma].
Since 2H=d(2d+1), cancel d and reduce modulo D=2d+1 to conclude D divides q(3Delta+2Gamma). Whenever both groups are macroscopic, all squared eigenvalues differ from d by O(sqrt(d)), so Gamma=O(sqrt(d)); Delta=O(sqrt(d)). The divisibility forces 3Delta+2Gamma=0. This gives the exact ledger
 2u=2p(d-1)-3t, 2w=2q(d-1)-3v.                  (L)
Indeed the cross-normalized quantities 2u+3t and 2w+3v coincide after division by p,q, and their weighted sum is 2H(d-1). In particular t and v are even integers.

For a submacroscopic group k=o(N), relabel so m~H/p. Its complement has trace t=o(sqrt(d)), because |v|=O(sqrt(d)) and mt+kv=-d. All macroscopic roots are within O(1) of a signed sqrt(d) by E, so p is even, with equally many positive and negative roots, and t=O(1). Along a subsequence t is fixed. If t!=0, then k is Omega(d^(3/2)) by the trace equation and |v| bound. Thus the other roots have squared deviations O(d^(3/4)) by E. Again 3Delta+2Gamma=o(d), so (L) holds. These roots have magnitude (1+o(1))*sqrt(d), and q odd; their sum has magnitude asymptotic to a nonzero odd multiple of sqrt(d). For the macroscopic group, its third power sum is 3dt+O(sqrt(d)) by expanding around the balanced signed sqrt(d) centers. For the other group, its third sum is d*v+o(d^(3/2)); k=Theta(d^(3/2)), so the trace identity yields tr A^3/d^3 -> 1+2t/p. The graph's triangle bound gives -p/2<=t<=0. By (L) t is even. If p=2, t!=0 is impossible. If p=4,q=1, t=-2 and v=e>0 is a positive integer singleton. (L) gives 2d=2e^2+3e+2, while count and trace give 2k(2e+1)=d(2d-3). Hence 2e+1 divides d(2d-3). Since 4d=(2e+1)(2e+2)+2, we have 8d(2d-3)=-8 mod (2e+1). The odd integer 2e+1 must divide 8, impossible for e>0.

## 2. Submacroscopic case t=0
The trace gives v=-a<0, k=d/a with a a positive divisor of d. Thus k<=d and a=O(sqrt(d)).

If p=2,q=3, bulk roots are +/-sqrt(d+B) with B integral. Second moment and k<=d give B=O(1). If a tends to infinity, k=o(d), so the fourth excess F/d^3 -> -1/2 would force 2B=-1/2, impossible. Take fixed a,B on a subsequence. Exact second moment and limiting fourth moment:
 w=(3-a-aB)d+a+(3-a/2)B,
 y=lim w/d=3-a(1+B)>=0,
 lim W4/d^2=3-a(1/2+2B).
The three-root Newton identity 6W4=3w^2+8v W3-6v^2w+v^4 and v=-a fixed imply W4/d^2->y^2/2. Consequently
 3a=(y-2)^2+2, and a divides 3-y.
For y>=4, 3a-3(y-3)=y^2-7y+15>0, impossible by divisibility. Checking y=0,1,2,3 leaves (y,a,B)=(1,1,1),(3,1,-1). In each case the exact second moment w has fractional part 1/2, contradiction.

If p=4,q=1, the singleton equals -a. Write U=u-4d. The exact second moment is
 (H-d/a)*U/4+(d/a)*(a^2-d)=-d(d-1).
Thus U/4=-1+1/a+O(d^(-1/2)). If a tends to infinity, integrality forces U=-4, and the exact identity then gives d=a^2-3a/2+1. The fourth sum of the four-root group satisfies
 U4-4d^2=4*[d(d-1)(1-d/2)-(d/a)(a^4-d^2)]/(H-d/a)
         =-(2a-1)(a^2-2a+4)/(a-1).
The numerator at a=1 is -3, hence a-1 divides 3, contrary to unbounded a. Otherwise fix a; U=-4+4/a exactly. The second moment simplifies to (a-1)(2a^2-a+2)=0, forcing a=1. Then
 U4-4d^2=4(d-1)(d+4)/(2d-1)=2d+7-9/(2d-1),
not integral for large d.

## 3. Both groups macroscopic: four roots plus singleton
For p=4,q=1 write singleton h (integer, |h|~sqrt(d)). By (L), d=h^2+3h/2+1. The four other roots are within O(1) of +/-h. Their sign imbalance relative to h must be negative, by trace cancellation and both multiplicities macroscopic. Thus t=-b h+c for b in {2,4}, c bounded integral; pass to fixed b,c. The count and trace give
 m[(b+4)h-c]=Hh+d=d[(d+1/2)h+1].
Since m is integral, polynomial division by the linear polynomial (b+4)h-c implies that h0=c/(b+4) is a root of the right-hand polynomial. Precisely, clear the fixed denominators in the rational polynomial quotient and remainder; its integer multiple of (b+4)h-c must divide the fixed remainder, so the latter vanishes as |h| tends to infinity. The quadratic d(h) is strictly positive on R; the other factor is (h+1)(h^2+h/2+1). Hence h0=-1 and c=-(b+4).
For any root written sigma*h+delta with sigma in {-1,1}, delta=O(1), cube = h^2*root + 2h^2*delta+O(|h|). The four-root offsets sum to c, the singleton offset is zero, and m/d^2->1/(b+4). Summing and using the zero total trace gives tr A^3/d^3 -> 1+2c/(b+4)=-1, contradicting nonnegative triangles.

## 4. Both groups macroscopic: two roots plus three
Take p=2,q=3. The odd three-root group has nonzero limiting sign imbalance, hence the two-root group must have both roots of the same sign to cancel its macroscopic trace. By (L) the pair trace equals 2h with h integral, |h|~sqrt(d). Its discriminant D0=2u-4h^2 is a bounded positive integer (the roots are distinct and within O(1) of h). Pass to fixed D0. The second moment ledger gives
 d=h^2+3h/2+1+D0/4.
The three-root group has trace v=-b h+c, b in {1,3}, c bounded integral; take fixed b,c. Then
 k[(b+3)h-c]=Hh+d=d[(d+1/2)h+1].
As in section 3, polynomial division forces h0=c/(b+3) to satisfy
 h0^3+3h0^2/2+(3/2+D0/4)h0+1=0,
because d(h0)>0. The same cube expansion, now with the two-root offsets summing to zero and three-root offsets summing to c, gives tr A^3/d^3 -> 1+2c/(b+3). Consequently -1/2<=h0<=0. The cubic excludes zero. Solving for D0,
 D0=-4(h0^2+3h0/2+3/2+1/h0).
For b=1, c=-2,-1 the values are 4,45/4. For b=3,c=-3,-2,-1 the values are 4,68/9,170/9. Only D0=4 is integral, so d=h^2+3h/2+2 and h even. Since v is even by (L), c even, leaving b=1,c=-2. The pair roots are h+1,h-1; its partner group has
 k=d(h^2+h+2)/4, m=d(h^2+3h+4)/8.
(The latter follows from 2m+3k=H.) Its fourth sum W4, obtained from the exact F identity, is
 W4 = 3h^4+12h^3+23h^2+(41h+33)/2 + (41h+6)/(2(h^2+h+2)).
The first part is half-integral since h even; the last term tends to zero. Thus W4 cannot be integral for large |h|. This exhausts the both-macroscopic case.

## Scope and attribution
Every contradiction uses integral multiplicity-group moments of actual graphs and the C4-free graph energy and triangle constraints. No new graph construction is asserted. The previous fixed-offset modular theorem is used only for x!=1; the exceptional x=1 even upper nearest band is the new scope. The canonical Erdős 552(ii) statement remains unproved. The scalar Lean companion audits exact ledger identities and arithmetic obstructions, not the full asymptotic extraction. Comprehensive novelty relative to external literature has not been established.
