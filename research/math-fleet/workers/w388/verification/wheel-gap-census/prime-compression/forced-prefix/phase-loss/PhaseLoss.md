# Prescribed early classes in a maximal primorial gap

Let Q(u) be the product of the primes at most u. Fix one residue b_p for each p≤u. Let Y_b(x) be the largest interval length [1,H] coverable by one residue at each prime p≤x with the early residues prescribed by b (for u>x the extra formal coordinates are irrelevant). The original Y(x) is the maximum over b. The following bound uses no sieve estimate:

    Y(x) − (Q(u)−1) ≤ Y_b(x) ≤ Y(x).

Start from a full cover of [1,H] and let a_p be its classes. By the Chinese remainder theorem the equations d+b_p≡a_p mod p, p≤u, have a solution 0≤d<Q(u). Move each row from a_p to a_p−d. If 1≤n≤H−d then n+d lies in the old interval and its old witness prime still hits n. Choosing H=Y(x), which is attained by the elementary primorial bound, proves the claim with natural-subtraction endpoints. The source formalizes both extremal functions on the registered Erdős 687 definition.

Consequently, uniformly over all b, the same asymptotic order and the same leading normalization can be studied after prescribing every class through any u=u(x) with Q(u)=o(Y(x)). In particular the published superlinear lower bound of Ford, Green, Konyagin, Maynard and Tao gives that conclusion for the largest prime cutoff with Q(u)≤x. This cutoff is asymptotic to log x by the prime number theorem. For fixed ε>0 one can instead take u=(1−ε)log x using only the elementary distinct-prime lower bound Y(x)≥π(x) and the PNT. The prescribed classes may all be zero, may vary with x, or may be adversarial. In particular, at that moving cutoff the full Erdős 687(i) growth statement for any proposed positive comparison f is equivalent to Y_0(x)=Θ(f(x)), with all prime classes through u fixed to zero. This leaves the larger-prime covering decisions unresolved.

There is a more precise finite description. Represent the b-vector by a CRT start c modulo Q(u), where the residue excluded at p is −c mod p. In the full primorial wheel let e range over occupied unit positions and let g(e) be the distance to the next unit on the periodic integer lift. If u≤x, then

    Y_c(x) = max(0, max_e [g(e)−1−((c−e) mod Q(u))]).

Indeed a positive run at a start t≡c lies strictly between one consecutive pair e,e+g(e). Its best start within that gap has distance ((c−e) mod Q(u)) from e. Conversely that start realizes its entire remaining suffix, if nonempty. In particular for each 0≤D<Q(u), at least D+1 of the Q(u) early vectors have height at least Y(x)−D. The mean height is at least Y(x)−(Q(u)−1)/2. If every old vector has been checked except a run of h consecutive CRT residues, the missing maximum can exceed the maximum of the checked entries by at most h: shifting the start forward by one reduces the optimum by at most one. This describes exact finite search coverage; no heuristic independence of the largest gaps is involved.

One census enumerates every full-wheel start through Q(19)=9,699,690 and compares its losses to the forward CRT bound. A second builds the ordered reduced residue systems by prime lifting, groups gap lengths by their starting residue, and evaluates the displayed formula independently. It checks every one of the 1,658,880 units at cutoff 19 and all 2,310 early vectors through 11. Both methods give the same loss histograms and all-zero heights. At x=19 the full height is 33. For prescribed primes through 3 the mean and maximum losses depend on the early vector, and the maximum loss is exactly 5=Q(3)−1. At cutoffs u=5 and 7 the maximal losses are 17 and 21; the all-zero class vector has optimum 18 in both cases. The literal complete census includes every smaller cutoff in the verification program.

## Necessary losses from the early reduced residue system

Let A(c) be the number of consecutive nonunits at or before c in the Q(u)-wheel, ending at c. Thus c−A(c) is its preceding or coincident unit. If F(c) is the constrained height at phase c, all A(c) sites immediately before the optimizing interval are covered by the old primes. Concatenating them with a completion witnessing F(c) gives A(c)+F(c)≤Y(x). The last new site c+F(c)+1 is necessarily an old unit: otherwise that same completion extends one more site. If δ(c)=Y(x)−F(c), the latter condition and δ(c)≥A(c) also give

    δ(c) ≥ A(c) + A(c+Y(x)+1−A(c)).

In particular the worst forced early phase loses at least Y(u) at every x≥u. This holds even when every phase has relative error tending to zero. The extended canonical Lean source formalizes the general left extension and this extremal lower bound. It requires neither an asymptotic result nor an assumption on which residue attains the large wheel maximum.

There is a uniform typical absolute loss. Let φ=φ(Q) and list the φ cyclic gaps d_i of the early reduced residue system. Across one gap the ages are 0,1,…,d_i−1; Σd_i=Q. Therefore, by Cauchy–Schwarz,

    (1/Q) Σ_c δ(c) ≥ (1/(2Q)) Σ_i d_i(d_i−1) ≥ (Q/φ−1)/2.

Also at most (D+1)φ early phases have δ(c)≤D, since any such phase is within D forward sites of some early unit. In particular, when u tends to infinity, a proportion 1−o(1) of all phases loses more than any specified D=o(log u), by Mertens' product theorem. The lower bound on the mean is (e^γ/2+o(1))log u. These assertions concern absolute errors; simultaneous relative agreement for Q(u)=o(Y(x)) was proved above. The integer census independently checks both endpoint constraints, the worst-case bound and the Cauchy–Schwarz inequality at every listed phase.

## Scope and sources

The directed translation follows from CRT and elementary wheel geometry. It is distinct in formulation from the earlier prescription of *specific surviving sites*, which can force an early class vector. Forced early residues here restrict the optimizer itself. No priority claim is made. [Ford, Green, Konyagin, Maynard and Tao, *Long gaps between primes*](https://doi.org/10.1090/jams/876) supplies the stronger asymptotic lower bound used in the log-cutoff corollary. The finite source and integer census do not depend on that external analytic result. The source is pending a registered-pin native check.
