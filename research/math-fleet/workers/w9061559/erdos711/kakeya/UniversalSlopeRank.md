# Universal slope space: rank obstruction to growing-length Hall deficiency

2026-12-08. Written mathematical deduction, not Lean/stock acceptance. The directional polynomial lemma is the one proved in DigitBoxKakeya.md. The new point is to obtain finite-field lines without any digit representation or carry assumption, using the actual equality pattern of the progression sites. No historical novelty claim.

## 1. Actual incidence cycle matrix

Let D be m distinct positive integer directions <= n, and choose an integer row x_d+j*d, 0<=j<k, for each, with k>=2. Let A be their union, of size s. Make a directed multigraph G on A with each consecutive edge oriented forward and labelled by its row d. Multiple edges, if present, are retained. Let B be its oriented vertex-edge incidence matrix (head +1, tail -1). Let T send the basis vector of every edge to the basis vector of its row in Z^D. Take an integral fundamental cycle basis of ker B, constructed from an undirected spanning forest, and let C be the matrix whose rows are the T-images of these cycles. Cycle signs follow the edge orientations.

For every field F, the set U_F of possible row slopes of functions f:A->F which are affine in the index of each chosen row is exactly ker(C:F^D->F^cycles). Indeed f(head)-f(tail)=u_d for every edge in row d; this has a solution precisely when every fundamental signed cycle sum vanishes. For sufficiency, integrate the assigned increments along the spanning forest from a chosen zero in each component; each remaining edge is consistent by its fundamental cycle. The same argument applies in arbitrary characteristic. In particular the integral vector of actual integer directions belongs to the kernel over every field, by reducing the function f(a)=a.

Write V_F for the quotient of F^A by the span of all vectors e_(x+2d)-2e_(x+d)+e_x at consecutive triples in the chosen rows. Write v_d=e_(x_d+d)-e_(x_d) in V_F. Every chosen row maps to an affine progression with vector v_d, and V_F^* is exactly the space of functions just described. Thus for nonzero d,e modulo a prime p, the normalized vectors v_d/d and v_e/e are equal if and only if e times the d-coordinate vector minus d times the e-coordinate vector belongs to the row space of C modulo p. This is an exact two-coordinate relation certificate; no bound on the length of a certificate is assumed.

## 2. Polynomial obstruction, with explicit finite constants

Take any prime p<=k. Let D_* be the directions not divisible by p, u=|D_*|, and t be the number of distinct vectors v_d/d for d in D_*. If u=0 the following assertion is vacuous. The actual coordinate functional l:V_Fp->Fp given by e_a -> a mod p sends all these normalized vectors to 1. Fix any integer h>=1 with p^h>=2t. Choose h independent uniform linear functionals L_i on V_Fp. Distinct normalized vectors collide under (L_1,...,L_h) with probability p^(-h), since their difference is nonzero. The expected number of colliding unordered pairs is t(t-1)/(2p^h)<=t/4. There is therefore a choice with at least 3t/4 distinct projected normalized vectors: a fibre of size r costs at least r-1 colliding pairs.

Map every site a to (L_1(e_a),...,L_h(e_a),l(e_a)) in Fp^(h+1). The image has at most s points and contains full lines in the selected normalized directions, since p<=k and d is a unit. The finite-field directional polynomial lemma gives

    s >= p t / (2^(h+3) (h+1)!).                    (1)

For completeness, if a set contains full lines for M normalized directions, take ceil(p^h/M) sheared copies to cover >p^h/2 directions. A polynomial of degree floor((p-1)/2) vanishing on their union would have leading homogeneous part vanishing on >p^h/2 normalized vectors, contrary to the grid root bound. Dimension counting and the ceiling estimate give cardinality >= p M/(2^(h+2)(h+1)!). Combining with M>=3t/4 proves (1).

Let mu be the maximum size of a normalized parallel class among the unit directions. Then s >= p u/(2^(h+3)(h+1)! mu). In particular for any subfamily with s<m, one must have t < C_h m/p, C_h=2^(h+3)(h+1)!, provided p^h>=2m. By Cauchy-Schwarz the number of unordered distinct unit-direction pairs whose normalized vectors coincide is at least (u^2/t-u)/2. If u>=m/2, this exceeds m p/(8 C_h)-m/2. Every such pair has the exact row-space relation of section 1.

There are u-t linearly independent such relations: choose a representative of each class, and relate all other members of that class to it. Their supports are disjoint between classes, and within a class each nonrepresentative coordinate appears in exactly its own relation with nonzero coefficient. Hence

    rank_Fp C >= u-t,   dim_Q ker C <= m-u+t.       (2)

The rational inequality follows because a nonzero minor modulo p is a nonzero integer minor. The statement does not assume that reduction preserves all rational relations.

## 3. Growing lengths and unrestricted phases

Fix 0<alpha<1, let k>=n^alpha (and take k<=n without loss, since k>=n already gives Hall), and choose h=ceil(2/alpha). For sufficiently large n, every prime p in [k/2,k] has p^h>=2n. The number of such primes is >=c k/log k by the prime number theorem (or suitable standard prime interval estimates). Each direction d<=n is divisible by at most log n/log(k/2) primes in that interval. Averaging gives some prime p with m-u <= C_alpha m log k/k. For a Hall-deficient family (s<m), (1)-(2) then imply

    dim_Q ker C <= C'_alpha m log k/k.              (3)

If all directions are primes >k, no directions are lost at any p and the stronger bound dim_Q ker C <= 2 C_h m/k holds, with the same fixed h. The conclusion is uniform in the independent starts, including negative and arbitrarily large offsets. In a large-modulus cyclic witness, the exact empty-gap lift in FiniteModulus.md transfers it to this integer setting.

Consequently any chosen family for which every nonempty subfamily has cycle-slope nullity greater than C'_alpha times its number of rows times log(k)/k has SDR at length k. For prime directions >k the log factor can be omitted. This is a sufficient *structural* polynomial-length matching criterion. It is not an unrestricted polynomial improvement: a configuration may have rational slope space of dimension one (only simultaneous rescaling of actual slopes), and the inequality does not prohibit this. In particular neither a large component count nor the existence of the actual nonzero integer slope vector alone proves the desired lower bound. The next mathematical question is to exclude near-full cycle rank using the actual short progression index structure, or to derive a contradiction from the many exact two-coordinate relation certificates simultaneously across primes. Neither is proved here.

## 4. Verification scope

The companion exact finite checker tests the equivalence of the site-constraint and fundamental-cycle formulations, independently computed ranks and normalized-pair certificates. Small checks cannot certify the asymptotic estimate or replace its written proof. No Lean or official verdict is claimed.
