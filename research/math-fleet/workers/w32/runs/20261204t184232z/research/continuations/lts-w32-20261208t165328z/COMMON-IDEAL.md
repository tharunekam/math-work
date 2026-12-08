# Common-ideal confinement of actual collision triples (research only)

Exact target Erdos661.erdos_661 remains open. This strengthens generation 74's primitive bisector bound, in the intrinsic coordinate model, not an assigned word model.

Let q be an odd squarefree product of split primes, T>=1, and S={z in Z[i]: 0<N(z)<=qT, q|N(z)}. Suppose a,b,c in S, b!=c, and N(a-b)=N(a-c). Write U=N(a)/q, V=N(b)/q, W=N(c)/q. Put b-c=g d, where g is the positive rational gcd of the two integer coordinates and d is primitive; M=N(d)>0, h=a dot d. The equality gives 2gh=N(b)-N(c)=q(V-W). Partition the primes of q into

 E: p|M and p|h;
 F: p does not divide M and p|h;
 G: p does not divide h.

Use E,F,G also for the products of the respective prime sets, so q=EFG. Then

1. E divides M and G divides g, the latter by 2gh=q(V-W) and odd squarefreeness.
2. At p in F, a is isotropic and perpendicular to d, whose norm is nonzero. Therefore a=0 mod p: the line perpendicular to d is nonisotropic. So F²|N(a), hence F|U.
3. At p in E, d is nonzero modulo p by primitivity, and isotropic. Its orthogonal complement is its own span, hence a lies on the same isotropic line as d. Also b dot d = h+gM/2 and c dot d = h-gM/2 modulo p, because b-c=g d and the norm difference identity. Thus b,c lie on that same line as well. Each of the two isotropic lines over F_p is the kernel of reduction modulo one of the two Gaussian primes over p. Multiplying the selected Gaussian primes over E gives a common Gaussian divisor of a,b,c of norm E. This uses no multiplier-coprimality or orientation-word assumption.
4. Since g² M=N(b-c)<=(sqrt(qV)+sqrt(qW))² and g>=G, M>=E, we have G²E <= q(sqrt(V)+sqrt(W))². Cancel EG>0 to obtain G<=F(sqrt(V)+sqrt(W))². Consequently

 q/E=FG <= F²(sqrt(V)+sqrt(W))² <= U²(sqrt(V)+sqrt(W))² <= 4TU².

Every actual collision triple therefore has a common Gaussian ideal factor of norm at least q/(4TU²). A sharper bound retains F and M/E: (q/E)(M/E) <= F²(sqrt(V)+sqrt(W))², by g>=G. In the equal-norm case V=W we have h=0 (integers), so G=1 and q/E=F|U, giving q/E<=U.

Define intrinsic pair conflict C(a,b) as the product of primes p|q for which det(a,b) is nonzero modulo p. This counts exactly those primes where the two actual points occupy distinct nonzero isotropic lines, excluding full (zero) slots; it is not a word Hamming product. Define triple conflict similarly with any of the three determinants nonzero. Every p in E is absent from these products, so the triple conflict divides q/E. In particular if C(a,b)>4TU² the label N(a-b) is unique among all opposite points at a. This is stronger than merely requiring both words to be separated, and remains valid with arbitrary coinciding word representations. If C(a,b)>U the label cannot repeat within the shell N(c)=N(b).

Global consequence: suppose A,B are disjoint masks of sizes m,n in S, K is the complete actual cross palette, and K<min(m,n)/2. For any p|q with p>4T³, no point can be zero modulo p (p would divide its positive radial norm <=T). Every point has one of two nonzero orientations at p. Any opposite-color point with different orientation from a pin has a unique label by the bound, since C>=p>4TU². So at most K opposing points have differing orientation, and every pin agrees with a strict majority of the opposite color. Two pins in the same color must agree (the two possible strict-majority subsets intersect), and then the other color must agree as well. Thus p divides every mixed squared distance. Multiplying over such primes proves that the product of p|q with p>4T³ divides the actual spectrum gcd. This improves the earlier 4T^4 cutoff for this intrinsic model; for primitive palettes, such primes rule out K<min(m,n)/2.

This does NOT contradict generation 72's quadratic word-conflict sharpness. In that example b has a filled slot at the primes of D, because its multiplier contains delta; the actual nonzero conflict is W, not WD. The unit-pin intrinsic threshold is linear in T. Indeed the same family has C(a,b)=W and W/T tends to one, so linear order is sharp (at those primes W neither pin nor b is full for the coprime family, and they use opposite factors; primes of D are full at b). The prior word-conflict bound remains relevant when full positions are counted as chosen orientation differences.

The new statement is an ordinary proof and candidate for Lean research extensions only. A lower bound on K in this restricted model, not a positive root construction, and no historical novelty claimed.
