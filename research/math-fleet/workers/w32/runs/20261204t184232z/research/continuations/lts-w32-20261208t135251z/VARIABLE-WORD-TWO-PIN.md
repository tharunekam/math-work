# Variable-word two-pin collision bound (research only)

Exact target Erdos661.erdos_661 remains open. This extends the generation-72 joint-opposite argument from one pin to two distinct pins in the SAME orientation word, with arbitrarily different opposing words.

## Theorem
Let q be squarefree, composed of odd split primes, and alpha_s a Gaussian product choosing one prime above each rational prime in q. Two pins a=alpha_s u and a'=alpha_s u' have distinct multipliers. Distinct opposing points b=alpha_t v and c=alpha_t' v' have V=N(v), V'=N(v') <= T. Suppose both actual equalities N(a-b)=N(a-c) and N(a'-b)=N(a'-c) hold. Partition q into G (all three words agree), W (t,t' agree opposite s), and D (t,t' differ); also write G,W,D for the rational products. Set U=N(u), U'=N(u'), L=N(u-u')>0, P=gcd(D,U,U'), E=D/P. Then

    W^2 <= P L (sqrt(V)+sqrt(V'))^2 <= 2 P L (V+V') <= 4 P L T.

In particular this bound uses the gcd of BOTH pin multiplier norms on D, not the whole pin norm, and it uses the square of the joint common-opposite product. It is necessary for actual repeated collisions, not a sufficient test for any distance equality.

## Proof
Cancel the common Gaussian factor gamma over G. On W choose w from the opposing words; the pin uses conjugate(w). On D let delta, beta, beta' be factors from s,t,t' respectively, all of norm D. Set z=beta*v-beta'*v' != 0. After cancellation, the pin and other points are conjugate(w)*delta*u, w*beta*v, w*beta'*v'. Subtract the two norm equality expansions (the opposing norm terms cancel):
    
    conjugate(w)^2 delta (u-u') conjugate(z) +
       w^2 conjugate(delta(u-u')) z = 0.
    
As w and conjugate(w) are coprime, and delta is coprime to w, this gives w^2 | (u-u') conjugate(z). Taking norms yields W^2 | L N(z).

For each p in E, at least one of u,u' has norm not divisible by p. Use the distance equality at that pin. Its factor lambda in delta is the same as one of beta,beta' and opposite to the other. The mixed label from the agreeing point is divisible by p, hence the other mixed label is too. Modulo conjugate(lambda) the difference to the disagreeing point is nonzero (pin not divisible by conjugate(lambda)), so the difference is zero modulo lambda. Hence both beta*v and beta'*v' are divisible by lambda, after cancellation of the factors at other primes. Thus E | N(z). Since E coprime W, W^2 E | L N(z). Positivity gives W^2 E <= L N(z). The triangle inequality gives N(z) <= D(sqrt(V)+sqrt(V'))^2. Substitute D=PE and cancel E>0. The remaining bounds use (sqrt(V)-sqrt(V'))^2>=0 and V,V'<=T. This proof includes D=1, W=1, and same opposing word; it does not need either pin coprime to all of q.

## Actual palette corollaries
Let m distinct pins share word s, and let n opposing points have arbitrary orientation representations and multiplier norms <=T. Let H be the diameter of the pin multipliers. Suppose for any two distinct pins and any two distinct opposing points P<=P0. If every pair of distinct opposing points has common-opposite product W>2 H sqrt(P0 T), no opposing pair can be at equal distance from two distinct pins. More generally let e count unordered opposing pairs with W<=2H sqrt(P0 T). A repeated collision for a pair outside those e is impossible. For each pin its n points fall into <=K nonempty actual distance fibers; by Cauchy-Schwarz the unordered equal-label pair count is at least (n^2/K-n)/2. Summing pins and using at most one incidence for each good pair and at most m for each exceptional pair gives

    m n^2 <= K (m n + n(n-1) + 2(m-1)e).

For m=n and e=0 this is K>=n^2/(2n-1)>n/2. No support separation between t,t' is required. If every pin norm is coprime to the product of primes where the opposing words vary, P0=1 even when each pin has large Gaussian gcd on W. More generally P0 can be taken as the maximum over distinct pin pairs of gcd(U,U',product of variable primes). The proof is for complete actual distances; e is a necessary-condition count, not the number of realized collisions.

## New growing-block regime, all pins high and noncoprime
Fix k finite successively separated blocks of split primes, each of weighted mass sum(log(p)/p)>=1, each of size >=3. Let Q be the product of all their primes, and Qmax the maximum product of one selected prime from each block. Choose two further split primes p1,p2, both much larger than Q^2 and 10 Qmax, and p2 arbitrarily large relative to p1 and Q. Put W=p1 p2, q=WQ, T=floor(W/8). Fix one pin orientation s. Each opposing word flips BOTH p1,p2 and exactly one prime from every block.

Write w_i for the factor at p_i opposite the pin. Take A multipliers of the following two types:
    u=w_i r, i=1,2,
    T/2 <= p_i N(r) <= T,
    gcd(N(r),Q p_(3-i))=1.
They may additionally be restricted to gcd(N(r),p_i)=1. Use all such multipliers, and B multipliers their conjugates, each assigned to one opposing word, with every word occupied. These are finite actual coordinates, not residue classes. For fixed k, choosing p1,p2 sufficiently large ensures both types nonempty and n=|A| larger than the number of words: for type i use large real r congruent to 1 modulo Q, avoiding the other prime and p_i; there are arbitrarily many such r as the other prime grows. In particular include three consecutive real r,r+1,r+2 in the type-1 annulus, chosen by r congruent 1 mod Q and avoiding p1,p2. This is possible by first choosing p1 large relative Q and then p2 large (avoid at most three residue classes mod p1); p2 is larger than the r range. Type 2 nonempty by the same argument with p1 sufficiently large; choose r far smaller than p1 and p2. Assign any surjection of the A multiplier list onto the opposing words for B.

Both colors have n distinct points: different types have different valuations at p1,p2, and different B words differ at a block prime where every multiplier is coprime. Cross-color equality would require both p1 and p2 to be filled with both Gaussian factors, whereas each multiplier fills exactly one; if types differ there is also a valuation mismatch. The palette gcd divides 2q p1 by the second finite difference of squared distances to any fixed b along the three consecutive type-1 pins. It is odd because those pins have both norm parities and q is odd. For each p_i choose a mixed pair with both multipliers of the OTHER type, so their difference is nonzero at both factors of p_i. For each block prime choose a B word flipping it; both multipliers are coprime to Q so its mixed label is not divisible by that prime. Therefore gcd=1.

All mixed pairs agree at all but one prime per block, so their covered weighted mass grows at least 3k/4. Raw radius/q <=sqrt(T/q)<=1/sqrt(8Q) ->0. Every pin in either color has norm >=T/2, and a nontrivial extra W factor. All possible common-opposite products at any pin are <=W Qmax; the previous single-pin bound W_common<=4 J P T does not exclude all collisions at any pin (J includes one p_i, choose both p_i >10 Qmax). This is not a claim that any collision occurs. The new two-pin theorem instead applies with P0=1 (D always divides Q) and H<=2sqrt(T). Every opposing pair shares W>4T, hence e=0 and K>n/2. This excludes a high-radial-budget, noncoprime-pin, primitive family despite increasing weighted prime mass and small physical height, without reverting to the unit-pin argument. No claim that this exhausts variable orientations or that it solves the root.

## Constructive repeated-collision witness
Let w=x+iy have split prime norm W. Set v1=-1+i conjugate(w), v2=-1-i conjugate(w). Suppose p!=W is a split prime dividing N(v2), and choose delta of norm p such that conjugate(delta)|v2. In q=Wp take s=(conjugate(w),delta), t=(w,delta), t'=(w,conjugate(delta)). Use opposing multipliers v1 and delta*(v2/conjugate(delta)). After division of coordinates by delta, opposing points become w*v1 and w*v2; pins become conjugate(w)*(1+j w) for integer j. Their normalized bisector is exactly the line of those pins: dividing further by conjugate(w), the midpoint is -w/conjugate(w), direction is w, and Im((-w/conjugate(w))/w)=Im(1/w)=-y/W. Therefore the two actual opposing points have equal distance at every such pin. Their orientation words really differ, so D=p; P may equal 1 even for nonunit pins. Finite experiment uses j=-1,1,2,3 and adds two opposite real multipliers in t' to balance 4+4, accepting only genuinely disjoint primitive palettes. This is a positive collision witness, not an asymptotic compression construction. Review and exact experiment receipts separate.
