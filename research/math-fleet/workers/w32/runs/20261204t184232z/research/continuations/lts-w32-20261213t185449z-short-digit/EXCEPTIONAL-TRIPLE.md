# Exceptional rational CRT triples: exact 4-point seed, primitive product lifts, and signature obstruction

RESEARCH ONLY. This is a positive geometric construction of robust actual equalities, not a solution of the balanced little-o target.

## Explicit exceptional seed

For odd coprime positive integers T,k with T>5k, let
  Q1=T, Q2=(T-k)^2+T^2, Q3=(T+k)^2+T^2.
Then Q3-Q2=4Tk, Q2 Q3=4T^4+k^4. All three are pairwise coprime: gcd(Q1,Q2)=gcd(T,k^2)=1, and gcd(Q2,Q3) divides 4Tk while Q2 is odd and coprime to T and k. If T is a product of split primes, so are Q2,Q3 (possibly with exponents), because they are odd primitive sums of squares. The word embedding uses weights w_i=Q1 Q2 Q3/Q_i, with the second and third local digit coordinates scaled by k.

Four original unscaled digit words:
  a1 = ((0,0),(3,2),(0,3))
  a2 = ((1,1),(0,1),(3,0))
  b1 = ((0,1),(1,3),(2,2))
  b2 = ((1,0),(2,0),(1,1)).
Colors a,b are original coordinate-sum parity. The four actual points are distinct by CRT. The a1-b1 difference word is ((0,-1),(2,-1),(-2,1)); a1-b2 is ((-1,0),(1,2),(-1,2)). The other two cross words are their negatives in reverse order. The unscaled local squared norms are (1,5,5) in both cases, but the Gram cross terms (d1 dot d2,d1 dot d3,d2 dot d3) are respectively (1,-1,-5) and (-1,1,3). Thus these are distinct formal Gram classes.

For any difference word, after scaling slots 2,3 by k, its norm is diagonal terms plus
  2*(Q1 Q2 Q3)*(k a Q3 + k b Q2 + k^2 c T)
with unscaled Gram entries a,b,c. The relation Q3-Q2=4Tk makes the two distinct Gram triples exactly equal in the actual squared norm. More directly, the first cross vector is
  (8 T^2 k^2, -(2T^2+k^2)^2),
so all four cross squared distances are
  ell(T,k) = (8T^2 k^2)^2 + (2T^2+k^2)^4.
This is a genuine K2,2 of one actual radius, with distinct Gram classes at every pin, for every admissible T,k. This does not use a formal coefficient envelope. In fact a1+a2=b1+b2 digitwise and the two physical diagonals are orthogonal.

## Growing primitive balanced family

Use b private triples. In the first choose k_1=1 and T_1 a product of split primes including 5, T_1>5. Inductively let k_g be the product of all earlier triple moduli and all earlier ell_i (odd positive), and choose T_g as a product of new split primes coprime to k_g, T_g>5k_g. The divergent split-prime weighted sum allows arbitrarily far separated new blocks with arbitrarily large sum log(p)/p. For every old prime p dividing k_g, Q2,Q3 are congruent to 2T_g^2, hence coprime to k_g. Thus all 3b moduli are pairwise coprime. The new ell_g is congruent to 16T_g^8 modulo any old p|k_g, so the ell_i are pairwise coprime. In each group Q2,Q3 are coprime to 5: first group T_1 divisible 5 and later k_g divisible 5. The local cross norm residue in slot1 is 1, in slots2 and3 is 5k_g^2; it is coprime to that slot's modulus, so gcd(ell_g,P_g)=1 (P_g=Q1 Q2 Q3).

Let P=product of all P_g. Embed the Cartesian product of the four-word alphabets by scalar weights P/Q at each slot, including the local k_g scales. Color by parity of the number of b-type local words. Exactly n=4^b/2 points per color, all distinct. The embedding and its difference-word map are injective: the coordinate ranges for comparing two differences are less than Q in every slot, using T>5k and Q2,Q3>18k^2. The possible local norm signatures in each group are exactly
  0: (0,0,0);
  AA: (2,10k^2,18k^2);
  BB: (2,10k^2,2k^2);
  AB: (1,5k^2,5k^2).
They are recovered from any actual label via the private rational moduli; all entries are < corresponding Q.

At every pin in both colors, switching any one local group to either opposite local color gives two targets at the actual squared distance L_g=(P/P_g)^2 ell_g. The b radii L_g are all distinct: the signature of one has a nonzero group g and zero other groups. Thus the number of distinct exceptional radii with at least two opposite targets grows like log n. This is NOT a single-radius multiplicity of 2b; private norm signatures prevent that particular amplification. For b>=2, gcd(L_1,...,L_b)=1: a prime dividing P is excluded by the corresponding group witness; a prime outside P would have to divide every ell_g, which are pairwise coprime. Thus the complete spectrum is primitive. All selected primes are active, since a single-group cross label is a unit at primes of its own group and divisible by every other group's primes. R/P <= sum_g [sqrt(2)/T_g + O(k_g/Q2_g+k_g/Q3_g)] can be made arbitrarily small by selecting T_g sufficiently large. The asymptotic construction may have enormous coordinate height, no polynomial height claim.

## Exact signature obstruction

A sequence of group types with an odd number of AB entries occurs in a mixed pair of the full parity masks: choose any local pair with each type, then if necessary reverse one AB choice to set the first color parity. Labels with different signatures are disjoint. Consequently
  K >= (4^b-2^b)/2 = n(1-2^{-b}).
This simple lower bound excludes the entire full family even though it has genuinely growing numbers of exceptional radii.

For arbitrary coupled submasks, use the actual ordered local pair counts r(0)=4,r(AA)=2,r(BB)=2,r(AB)=8. For each signature, the number of actual mixed edges is at most the product of r. Therefore
  K >= sum_{(a,b) in A x B} product_g 1/r(type_g(a,b)).
The positive local 4-by-4 kernel M with entries 1/r(type) has row and column sums one: row entries are 1/4 (self), 1/2 (other point of same type), 1/8 and 1/8 (opposite type). The joint probability mu(x,y)=M(x,y)/4 has uniform marginals. The right hand side equals 4^b times mu^b(A x B).

Here is an elementary dimension-free reverse moment fact, included to avoid requiring an unverified numerical exponent. For any fixed strictly positive finite joint law mu with uniform marginals, there is p in (0,1) such that for all nonnegative local functions f,g,
  E_mu(fg) >= (E f^p)^(1/p) (E g^p)^(1/p).
Proof: normalize both means to one, so their values lie in [0,m] and the parameter space is compact. At p=0 the right side is the product of geometric means; AM-GM gives the inequality, strictly unless both functions are constant. If a function has a zero, strictness holds because the kernel is positive and each mean is one. The power means converge uniformly to the geometric mean as p decreases to zero by monotonicity, continuity on the compact space, and Dini's theorem. Hence one sufficiently small p works outside any fixed neighborhood of the constant pair.

Near the constant pair write f=1+u,g=1+v with mean-zero u,v. Maximal correlation rho<1: equality in Cauchy-Schwarz for a nonzero centered pair would force u(x) proportional to v(y) for all x,y since mu has full support; compactness of the two unit spheres gives strict inequality. Thus E_mu fg >=1-rho(E u^2+E v^2)/2. Uniform Taylor expansion of the power mean for p in [0,p0] near 1 gives 1-(1-p)E u^2/2+O(||u||_infty E u^2), including p=0 by continuous extension (expand log mean and exp). Choose p0 with 1-p0>rho, then a sufficiently small neighborhood: the product of the two power means is at most 1-rho(E u^2+E v^2)/2. Together with the compact complement this proves the claim for one positive p. Tensorize by applying the local inequality to the last coordinates for each fixed pair of prefixes, then inductively to their p-means; this is valid without any independence assumptions inside either mask. For indicators of masks of densities alpha,beta it yields mu^b(A x B)>=(alpha beta)^(1/p).

Consequently K >= 4^b (alpha beta)^(1/p), with an absolute but not explicitly optimized p for this four-symbol kernel. Every fixed-positive-density pair of submasks fails root-scale compression. The estimate does not uniformly rule out masks with density vanishing as an accuracy parameter changes. No assumption about norm collisions within signatures is made.

## Review and dead ends

The four-word pattern was located by exact symbolic search for a one-radius K2,2 with distinct Gram classes at every vertex. A larger 2-by-4-by-4 square-word seed has a 482+482 stable all-pin exceptional core after removing 30+30 pins, but the four-point explicit seed suffices for the robust construction. We do not claim any general global palette compression from either seed. The smaller 2-by-3-by-3 ambient seed's all-pin pruning dies after rounds 80,48,24,0 per color, so simply pruning initial exceptional pins does not always work. Full parity products of the four-point seed are excluded by the signature bound; the reverse-moment argument extends this to fixed-positive-density masks. All of these are ordinary mathematical arguments, not fully kernel-formalized or externally reviewed. The checker is research-only. No official root or upstream filing.
