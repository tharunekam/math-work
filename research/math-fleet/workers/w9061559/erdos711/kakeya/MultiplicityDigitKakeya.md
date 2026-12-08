# Multiplicity Kakeya and deterministic carry segments

2026-12-08. Written mathematics, restricted direction families. No Lean/stock verdict and no claim of historical novelty. This strengthens DigitBoxKakeya.md, but does not solve the unrestricted prize or general modular child. The finite-field argument is a partial-direction, partial-line version of the method of multiplicities (Dvir–Kopparty–Saraf–Sudan, https://arxiv.org/abs/0901.2529); the proof is included to fix the constants.

## 1. Partial lines in many directions

Let p be prime, r=h+1>=2, and S subset F_p^r. Suppose that for each v in V subset F_p^h, one affine line of direction (v,1) contains at least t distinct points of S, 2<=t<=p. Put m=|V|>0 and delta=m/p^h. Then

    |S| >= (t delta p/(t-1+delta p))^r.                       (1)

Here is the multiplicity interpolation proof. For a polynomial F, mult(F,x) is the least total degree of a nonzero coefficient of F(x+Z); Hasse derivatives are those coefficients. The derivative F^(a) has multiplicity at least mult(F,x)-|a|, as follows from the identity for repeated Hasse differentiation (the coefficient at b is binom(a+b,a) F^(a+b)(x)). The multiplicity sum of any nonzero degree-e polynomial in h variables over F_p is at most e p^(h-1). For h=1 this is the univariate root multiplicity bound. For h>=2 write f(y,z)=sum_{j<=j0} f_j(y) z^j with f_{j0} nonzero. At fixed y choose a derivative a of order k=mult(f_{j0},y) whose value there is nonzero. Then g(z)=f^(a,0)(y,z) is nonzero of degree j0, and mult(f,(y,z))<=k+mult(g,z). Sum over z and then y; induction gives p*(e-j0)*p^(h-2)+j0*p^(h-1)=e*p^(h-1).

Let c<t delta p/(t-1+delta p). It suffices to treat c>=1, since S nonempty. For positive integer multiplicity s tending to infinity take D=floor(c s). If |S| binom(s+r-1,r)<binom(D+r,r), linear algebra produces a nonzero polynomial F of degree at most D with multiplicity >=s at every point of S. Write e for its actual degree and F_e for its leading homogeneous part. Necessarily D>=e>=s (otherwise a nonzero polynomial could not vanish to order s even at one point). Put

    A=ceil((ts-D)/(t-1)).

Then 1<=A<=s, and for each |a|<A, F^(a) restricted to any of the chosen lines has degree <=e-|a| and at least t roots with multiplicity >=s-|a|. Indeed t(s-|a|)>D-|a|. It vanishes identically, so F_e^(a)(v,1)=0. In particular the nonzero dehomogenization F_e(v,1) has multiplicity at least A at each v in V (use derivatives in the first h coordinates). Its multiplicity sum is therefore at least m A, but the preceding sum bound gives m A<=D p^(h-1). This is impossible: the strict choice of c implies (ts-D)/(t-1)>D/(delta p). Thus |S|>=binom(D+r,r)/binom(s+r-1,r) for every sufficiently large s. Take s to infinity, then c to the stated threshold. This proves (1), with no restriction on the characteristic or on t other than 2<=t<=p.

## 2. Remove the factorial and make dependence on the directional count linear

Set b=ceil(log_2 r), eta=1-1/r and T=b ceil(p^h/m). Random independent shears (y,z)->(y+zw,z) translate the normalized direction set. The expected fraction of directions missed by all T copies is (1-m/p^h)^T<=2^(-b)<=1/r, since (1-x)^(ceil(1/x))<=exp(-1)<1/2. Hence there is a union S' of T sheared copies, with at least eta p^h directions and |S'|<=T|S|. Apply (1), using T<=2b p^h/m:

    |S| >= m/(2 b p^h) * (t eta p/(t-1+eta p))^r.           (2)

For full lines t=p, use eta p/(p-1+eta p)>=eta/(1+eta). Thus the right hand base in (1) is >=(p/2)(1-1/(2r-1)). Bernoulli gives (1-1/(2r-1))^r>=1-r/(2r-1)>=1/3. Consequently

    |S| >= p m / C_r,   C_r=6*2^r*ceil(log_2 r).            (3)

This replaces the factorial constant 2^(r+1)r! in the earlier digit-box theorem. Formula (2) also allows only partial lines, not necessarily consecutive parameters.

## 3. Integer lifts, including a deterministic carry budget

Let w_0=1, w_{i+1}=B_i w_i for integer radices B_i>=2, i<h. Each positive direction d is written as d=a_d w_h+sum_{i<h} v_{d,i}w_i with signed digits and a_d not divisible by p. Let mu be the maximum number of selected distinct directions sharing the same normalized projective direction v_d/a_d modulo p.

For an arbitrary-phase p-term integer row, the no-carry translation argument from DigitBoxKakeya.md gives goodness probability g_d=prod_{i<h}(1-(p-1)|v_{d,i}|/B_i) when the factors are positive. One common translation retains at least sum g_d good rows; their field image contains full affine lines in at least (sum g_d)/mu normalized directions. Thus (3) gives

    |union| >= p sum_d g_d / (C_r mu).                       (4)

In particular p min_d g_d>=C_r mu suffices for Hall matching of every subfamily.

There is a second deterministic lift, requiring no goodness assumption. For a row starting at any integer x, write x=z w_h+sum_i y_i w_i with 0<=y_i<B_i. Define prefix increments D_{d,i}=sum_{l<i} v_{d,l} w_l, i=1,...,h, and prefix initial value Y_i=sum_{l<i} y_l w_l in [0,w_i). The carry into digit i at parameter j is exactly

    c_i(j)=floor((Y_i+j D_{d,i})/w_i),   c_0(j)=0.

Indeed the i-th actual lower digit is y_i+j v_{d,i}+c_i(j)-B_i c_{i+1}(j), and the top digit is z+j a_d+c_h(j); these identities follow by successive Euclidean divisions, including negative starting integers and signed increments. For each i the carry is monotone in j (either sign). Between j=0 and j=p-1 it changes at most ceil((p-1)|D_{d,i}|/w_i) times. Hence the whole carry vector is constant on at least one consecutive segment of length

    t_d >= ceil(p/(1+sum_{i=1}^h ceil((p-1)|D_{d,i}|/w_i))).

On such a segment the field digit image is a portion of a line of direction (v_d,a_d), with distinct parameters since 0<=j<p and a_d is a unit. If the displayed lower bound is >=t>=2 for all rows, then (2) yields

    |union| >= [m/(2 b p^h mu)] * (t eta p/(t-1+eta p))^r,  (5)

where m counts the original rows. Thus (5) is a Hall criterion even if individual carry fractions exceed one, so the earlier full-line random-translation argument does not apply. This works for arbitrary starts without selecting a translation, and signed lower digits. The geometric sum can bound |D_{d,i}|/w_i by sum_{l<i}|v_{d,l}|w_l/w_i, but the exact signed prefix may be smaller.

## 4. Explicit denser growing-dimensional families

Fix an integer J>=4. Let h tend to infinity, r=h+1, b=ceil(log_2 r). Choose a prime p between A_h and 2 A_h by Bertrand, where

    A_h = C_r (2J)^h = 12 b (4J)^h.

Take Q=pJ-1, B=2(p-1)Q+1, and all (pJ)^h distinct positive directions

    d=B^h+sum_{i<h} v_i B^i,   0<=v_i<=Q.

They lie in (n/2,n] for n=2B^h because Q<B-1. Each normalized field direction has exactly J^h preimages, and each no-carry probability is at least 2^(-h) (strictly greater for finite p). Since p>=C_r (2J)^h, (4) and Hall give distinct representatives for arbitrary independent p-term rows of all these directions.

The density is quantitatively larger than the earlier growing-dimensional example: B<=2J p^2, m=(pJ)^h, so

    m/sqrt(n) >= (J/2)^(h/2)/sqrt(2).

For J=4 this is >=2^((h-1)/2). With fixed J, log p=Theta(h), log n=Theta(h^2). Thus for absolute c,C>0 along this explicit sequence (J=4),

    m >= sqrt(n)*exp(c sqrt(log n)),     k=p<=exp(C sqrt(log n)).

All phases are allowed. In a common interval, width n*p suffices, hence n exp(O(sqrt(log n))) for these families. This improves the previous growing-dimensional construction's subpower factor and achieves more than sqrt(n) directions, not just n^(1/2-o(1)). At fixed h it also removes the factorial from the sufficient matching constants. The partial-line lift (5) is a separate extension.

## 5. What remains open

The argument does not establish an efficient covering of all periods by these digit families. Dense unrestricted directions, especially primes, need a different mechanism. For example, in the displayed boxes the requirement J^h<=p/C_r times the goodness factor limits the density gain to a subpower factor when p is subpower. Formula (5) only gives a useful expansion coefficient if the number of carry segments is controlled; arbitrary digits can have order p carry changes. No unrestricted polynomial exponent or general modular integer-power case is established. The written prime-scale endpoint, and its independent-block refinement, are unchanged. Exact finite arithmetic checks below are separate from the asymptotic proof and are not Lean verification.
