# Bounded additive rank shells via real-algebraic specialization

2026-12-07, w57 generation 2. Written mathematical proof, not Lean-verified. This removes the fixed-field and single-parameter assumptions in the previous shell arguments for a bounded number of generators. The external real algebraic geometry theorem and the prior written number theory are explicit inputs.

## 1. Abstract shell theorem

Fix r >= 1 and eta > 0. There is a constant C(r,eta) such that for every integer L >= 2, every choice of complex numbers u_1,...,u_r (no restrictions on arithmetic, relations or lengths), and every finite subset S of

    {sum_j c_j u_j : c_j in Z, |c_j| <= L}

whose elements have the same positive modulus, one has |S| <= C(r,eta) L^eta. The constant is uniform in the generators and in the shell radius. This is a statement about distinct *values*, not coefficient representations.

Proof. If S is empty there is nothing to prove. Otherwise at least one generator is nonzero. Rescale all generators by the positive maximum modulus so that their real and imaginary parts lie in [-1,1]. Choose one coefficient vector c for each element of S, and write W_c(X,Y)=sum c_j X_j + i sum c_j Y_j. In 2r real variables impose the following finite system, where c0 is a chosen coefficient vector:

    |W_c|^2 - |W_c0|^2 = 0               for every c,
    |W_c0|^2 > 0,
    |W_c - W_d|^2 > 0                   for distinct chosen c,d,
    4-X_j^2-Y_j^2 > 0                   for every j.

Here |W|^2 means the sum of the squares of its real and imaginary linear forms, a real integer polynomial. The system is satisfiable at the normalized original generators. It is bounded, all degrees are at most two, and all integer coefficients are O(L^2), uniformly for fixed r. The number of constraints can grow: this does not affect the degree or coefficient-bit-size bounds used below. No unit-step consistency constraints or original diameter value need to be preserved.

Apply the bounded sign-component sampling theorem of Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*, second ed. (2006), Theorem 13.11, https://doi.org/10.1007/3-540-33099-2. The precise form used here is that a nonempty bounded realizable sign condition on integer polynomials of degree <=d in k variables and coefficient bit size <=tau has a real univariate representation with degree bounded by O(d)^k and coefficient bit size bounded by tau d^{O(k)}; the constants do not depend on the number of polynomials. See also Frederiksen, *Semi-algebraic Tools for Stochastic Games* (2015), Theorem 3.6, printed p.33 (PDF page 47), https://pure.au.dk/ws/files/428892444/Thesis.pdf#page=47, for this exact bounded-component formulation. Thus there are an integer polynomial f, a real root t of f, and integer polynomials g_0,g_1,...,g_{2r}, with g_0(t) != 0, representing a point of the system by

    X_j = g_j(t)/g_0(t),  Y_j = g_{r+j}(t)/g_0(t).

For constants B>=1 and A>=1 depending only on r, all these polynomials have degree <= B and all coefficients have absolute value <= L^A (enlarging A to absorb constants for L>=2). The bound on coefficients comes from tau=O(log L), not a polynomial bound on bit size in the number of constraints. This independence is important.

Let a be the nonzero leading coefficient of f. The algebraic number a t is integral (substitute T=Z/a and multiply f(Z/a) by a^(deg f-1)); all conjugates of t have modulus <=1+L^A by the Cauchy root bound. In K=Q(t,i), of degree <=2B, define

    b_c = a^B sum_j c_j (g_j(t)+i g_{r+j}(t)).

These are algebraic integers: a^B t^h is integral for 0<=h<=B, and i is integral. They are the specialized W_c values multiplied by the same nonzero real factor a^B g_0(t). Consequently they are nonzero, pairwise distinct and of one common physical modulus. In particular no solution of the equalities with collapsed vectors is allowed. Every conjugate of b_c has modulus at most

    V = 2r L (B+1) L^A (1+L^A)^B L^(AB),

a fixed power of L times a constant depending on r.

Use the two uniform number-theoretic lemmas in BOUNDED-HEIGHT-NORM-SHELLS.md directly for these integers. For clarity, in the compositum K conjugate(K), the equality b_c conjugate(b_c)=b_d conjugate(b_d) implies equality of absolute norms in K by applying the norm and its invariance under conjugation. Their common absolute norm N is a nonzero positive integer <= V^M, M=2B. At most tau(N)^M integral ideals have norm N, by prime-ideal factorization and at most M prime ideals over each rational prime. Here tau(N) denotes divisor count, not input bit size.

For a fixed principal ideal with one representative b, every other representative with conjugate moduli <=V is b times a unit. All conjugates of a nonzero integral representative are >= V^{-(M-1)} in modulus, by the nonzero integer norm. The log moduli of these units therefore lie in a box of side 2M log V. There is a uniform positive separation delta_M in sup norm for nonzero log vectors of units of degree <=M: those with log moduli in [-1,1] have monic integer minimal polynomials of bounded degree and bounded coefficients, hence form a finite set. Similarly the units with all log moduli zero form a uniformly finite set of size <= U_M. Partitioning the log box into cubes of side delta_M/2 bounds the fiber by U_M(2+4M log V/delta_M)^M. The quotient of two units in one cube has all conjugates of modulus one, which justifies the multiplicity bound.

Hence the count is at most

    tau(N)^M U_M (2+4M log V/delta_M)^M.

For every epsilon>0 the elementary divisor estimate tau(N)<=C_epsilon N^epsilon holds. Since V is polynomial in L with fixed exponent, choose epsilon small enough that the divisor factor is O(L^(eta/2)); the log factor is O(L^(eta/2)). This gives |S| <= C(r,eta)L^eta as claimed. The argument does not require the specialized directions to correspond to an actual configuration, only to realize the equal-length distinct shell.

## 2. Original optimizer application

Use the previously native-verified W57.ChordCount.exists_connected_core_with_many_diameters (run 47478956837; receipt exterior-4d4d51c/exterior-receipt.json): an original triangle-free global optimizer with n>=3 has a unit-connected subset of full diameter D carrying k>=D unordered diameter chords. The 2k oriented diameter vectors are distinct. Indeed, if two oriented diameter vectors agree, with starts differing by h!=0, the sum of crossed squared distances is 2D^2+2|h|^2, contradicting the original diameter upper bound.

Suppose this connected core's unoriented unit edges use at most r different directions. Choose one oriented unit generator for each direction, padding by zero if necessary. Each diameter vector is a sum of at most n-1 signed generators along a simple contact path, so every coefficient is bounded in absolute value by L=max(2,n). Disk packing gives n <=(2D+1)^2 <=9D^2 for D>=1. Apply the abstract theorem with eta=1/4:

    2D <= 2k <= C(r,1/4) L^(1/4) <= C'(r) sqrt(D).

Thus D is uniformly bounded in r, and so is n. Equivalently, for every fixed r there is N(r) such that every original global optimizer of n>=N(r) whose critical unit-contact core uses at most r unoriented directions contains an exact unit equilateral triangle in the original set. Any sequence of original triangle-free optimizers with n tending to infinity must have its number of critical-core unit directions tending to infinity. No algebraicity, genericity, rational independence, common Gram denominator, or consistent labeling is needed.

More generally, for fixed r,s>=0 (r positive integer), the same conclusion holds if the original oriented diameter vectors, or each core contact step, have integer representations in r arbitrary complex generators with coefficient sizes O(D^s). For the step formulation, simple paths give coefficients O(D^(s+2)); apply the abstract shell bound with eta small enough that the count is O(sqrt(D)). This is bounded *additive complexity*, not a claim that arbitrary real vectors have short representations in two generators.

## 3. Scope and remaining gap

This is a conditional theorem about original optimizers, using true global optimality through the native chord multiplicity. Specialization is only an arithmetic device for counting the original distinct vectors; it is not a new minimizer, a deformation, or an inference from approximate to exact triangles. No unconditional bound on the direction count or additive complexity of arbitrary optimal cores has been proved. In particular the n/19 nonunit matching is not ruled out in unrestricted configurations. The sampling theorem and the norm and divisor estimates are not formalized in this worker's Lean sources. This note is a research checkpoint, not an OMA.solution or an independent kernel receipt.
