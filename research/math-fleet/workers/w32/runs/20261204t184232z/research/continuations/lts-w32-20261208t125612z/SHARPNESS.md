# Quadratic exponent sharpness and global high-prime obstruction

Research only; not the root.

## The unit-pin exponent two is necessary

Put w=10k+i, delta=5k+(5k+1)i, W=N(w)=100k^2+1, D=N(delta)=50k^2+10k+1, and T=2D. Restrict to positive integers k such that W and D are squarefree. They are coprime: 2D-W=20k+1, and 4W-(20k-1)(20k+1)=5; neither W nor D is divisible by 5. Both are odd, and all their prime factors are split primes since W=(10k)^2+1 and 2D=(10k+1)^2+1. Thus q=WD is a squarefree split-prime product and w,delta select exactly one Gaussian factor over each of their primes.

There are infinitely many such k by an elementary counting argument. Among 1<=k<=X, any square prime divisor of W or D is a split prime p>=13 with p<=11X+2. Each of the two polynomials has at most two roots modulo p^2: after multiplication by 2 where needed and an invertible linear change of variable, they reduce to x^2+1, whose roots modulo p are simple and lift uniquely. Thus at most 4(X/p^2+1) k are forbidden by each p. The total number forbidden is at most
    4 X sum_{j>=13} 1/j^2 + 4 pi(11X+2) <= X/3 + o(X).
Here pi denotes the prime counting function; Chebyshev's elementary upper bound suffices. Hence arbitrarily large k are admissible. No unproved squarefree-value conjecture or simultaneous-primality hypothesis is used.

Define a=bar(w) delta (a unit-multiplier pin), v=delta(1+i), y=1-bar(w), b=w bar(delta) v, c=w delta y, e=w bar(delta). The three words for a,b,c respectively have factors (bar(w),delta), (w,bar(delta)), (w,delta); the multiplier for a is 1, N(v)=T and N(y)<=T. Since bar(delta)(1+i)=1+bar(w), after division by delta the points a,b,c become bar(w), w+W, w-W. The last two have equal distances to the pin: each mixed squared norm before division is D(W^2+4). The actual points are distinct. But d(s,t)=WD and
    d(s,t)/T^2=W/(4D) -> 1/2.
Consequently for unit pins the T^2 order of the joint-opposite far threshold cannot in general be replaced by o(T^2). Constants and dependence on U remain open.

This sharpness can be realized with a primitive balanced complete palette, not just three points. Take
    A={a,2a,3a,ia,-ia},
    B={b,c,-a,-2a,e}.
All coordinates are distinct: b,c have multiplier norms >9, and the unit e has the opposite orientation at every prime of q, unlike any unit of the a word. The other norm and unit comparisons are immediate; b != c by their difference 2W delta. All multipliers obey the budget T. Distances 4q and 9q from A to B force the integer palette gcd to divide q. The pair a,e has opposite orientation everywhere and unit multipliers, so its norm is coprime to q, proving gcd 1. The equal actual labels at a persist. Raw radius/q <=sqrt(T/q)=sqrt(2/W) tends to zero. These configurations have five points per color; they demonstrate sharpness of a pin-collision threshold, not asymptotic compression in the point count.

The exact Python enumeration tests every k=1,...,5000, retaining precisely the squarefree cases by trial division using a prime sieve. It evaluates all 25 distances in each retained balanced configuration, checks the gcd, disjointness, norms and equality, and records actual palettes and extremal examples.

## Global consequence for arbitrary masks

With all nonzero Gaussian multiplier norms <=T and arbitrary representations in the squarefree orientation model, write R=4T^4. The theorem in JOINT-OPPOSITE.md proves that each pin has at most K opposite points at word-conflict product >R (their actual distance labels are unique among ALL opposite points). The same holds for pins in either color. If K<min(|A|,|B|)/2, every vertex has more than half of the opposite color as near-word neighbors. Every two same-color vertices share a near-word neighbor. Every two opposite-color vertices can be joined by a path of at most three near edges (choose a near neighbor of the first, then a common near neighbor of that vertex and the second). Since the multiplicative Hamming distance obeys d(x,z)<=d(x,y)d(y,z), all same-color word products are <=R^2, all cross-word products <=R^3. These are necessary conditions on actual low-palette configurations, not sufficient conditions.

In particular every prime p|q with p>R has constant orientation on the connected near graph, hence throughout both colors. That factor divides every coordinate and p divides every actual squared norm. Thus the product of ALL p|q with p>4T^4 divides the spectrum gcd. A primitive complete spectrum with such a prime necessarily has K>=min(|A|,|B|)/2. This holds without global code separation, density, or flip closure. A candidate with growing separated blocks and primitive gcd must therefore increase its radial budget enough that every prime in q is at most 4T^4, and in the presence of a unit pin almost all opposing words must have conflict product <=4T^2. These restrictions still leave substantial open families.

## Review notes

The new factor E in the joint theorem is genuinely necessary: the two full-color experiments at T=36 and T=64 give respectively 1695 and 5430 collisions with E>1 and W>1. Their archived exact witness U=26,W=13,D=5,J=1,E=5,N(z)=130 uses a cross-component collision. In the T=36 and T=64 experiments the old necessary-condition ambiguity graph is a complete graph within each of the three macro clusters, but all actual far-macro labels are unique at every pin; near-component collision pairs really occur. The independent replay checks the actual equalities and all factors, not merely potential residue counts. The asymptotic growing-block construction and the sharpness family are separate statements. All numerical tests are bounded experiments. Same-worker independent computations, not external human review or kernel verification.
