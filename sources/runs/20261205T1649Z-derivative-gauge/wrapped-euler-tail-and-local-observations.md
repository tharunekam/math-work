# A multiscale wrapped limit for the independent Euler tail, including local conditioning

Let Y=sum_p B_p w(p), w(p)=log(p/(p-1)), with independent prime bits Pr(B_p=1)=1/p. Use e(v)=exp(2 pi i v). Fix 0<c_1<...<c_d and, for a real Z, write Z^circ_H=(H^(c_i) Z mod 1)_(1<=i<=d) in the d-torus. Fix a>0 and decompose Y=S+T at Q=H^a, S using p<=Q and T using p>Q. We use H->infinity through reals.

**Tail law.** Take a positive random variable B with Pr(B>=s)=min(1,a/s) for all s>0. Conditional on B, put coordinate i equal to zero if c_i<=B and otherwise equal to an independent uniform circle variable. Denote this law by Lambda_a. Then T^circ_H converges weakly to Lambda_a. For an arbitrary fixed prefix assignment, add its deterministic phase to this limiting kernel; convergence against translates of any fixed continuous test is uniform in the assignment. The atom at the origin has weight min(1,a/c_d). When a<c_1 the fully uniform component has weight 1-a/c_1. Population between those components consists of exactly the successive-coordinate mixtures in the definition.

**Local observation.** More generally let W_H be any positive weight on the real line with log-Lipschitz constant at most C Q (a fixed C), with W_H(S),W_H(Y) integrable. Any measurable event or nonnegative integrable weight depending only on the prefix can be imposed simultaneously whenever the resulting normalizer is finite and positive. Normalize the full law using W_H(Y) and the prefix restriction; normalize the analogous law of S^circ_H using W_H(S) and the same restriction, and call its phase distribution nu_H. For every continuous torus test f,

    E_full,weighted f(Y^circ_H) - integral f d(nu_H * Lambda_a) -> 0.          (1)

The error is uniform in all these observation weights and prefix restrictions. Thus at scale 1/Q, an exponentially localized observation e^(-Q|Y-y|) at any y has the specified uniform component in every subsequential fine-phase limit. There is no assumption whatsoever on a derivative or local mass at y.

For one frequency H^c with c>a, each limiting measure is (1-a/c) times uniform plus (a/c) times a probability. In particular the asymptotic probability of any fixed open phase interval J has lower limit at least (1-a/c)|J|; the complementary closed interval gives the analogous upper bound. For several frequencies the same lower bound with c_1 applies to every open multidimensional box. If the observation scale r_H is subpower, log(1/r_H)=o(log H), positive gates with log-Lipschitz constant O(1/r_H) give asymptotically independent uniform phases at every fixed finite collection of strictly increasing positive exponents. This last conclusion holds also with an arbitrary restriction to the prime prefix p<=H^o(1) and is uniform over the choices within this growth envelope. It applies at the logarithmic centre log(4/3).

## Characteristic function of the tail

For a nonzero integer character k=(k_1,...,k_d), write c=c_j for the largest exponent with k_j nonzero and t=sum k_i H^c_i. Then |t| is asymptotic to |k_j| H^c. Since p>H^a the logarithm of the Euler product for E e(tT) is

    sum_(p>H^a) (e(t w(p))-1)/p + O(H^-a).

Indeed each factor is 1+O(1/p); for each H the leading series is absolutely convergent at its infinite end because w(p)=O(1/p). If c<=a, the expectation bound |t| E T << H^(c-a)/log H proves convergence of the character to 1.

If c>a, fix delta between 0 and (c-a)/2. On H^a<p<=H^(c-delta), the sum of e(t w(p))/p tends to zero. Apply the W28 prime-odds exponential sum on each dyadic prime interval of scale U. Its normalized phase frequency |t|/U is between fixed positive powers U^eta and U^M, with eta>0 and M finite depending on a,c,delta and k. The available bound saves a fixed power of U and is valid for clipped intervals. Replacing odds 1/(p-1) by 1/p costs O(H^-a) overall. Even summing O(log H) dyads gives o(1). By Mertens, the sum of the negative constants over this portion tends to -log((c-delta)/a). The intermediate range H^(c-delta)<p<=H^(c+delta) has absolute contribution bounded by 2 log((c+delta)/(c-delta))+o(1). Beyond it the bound |e(tw)-1|<=2 pi |t|w gives o(1). Send delta to zero and exponentiate. The limiting character is min(1,a/c), a positive real number independent of the nonzero coefficients of k.

The proposed Lambda_a has exactly these characters: a nontrivial Haar coordinate makes the conditional character vanish, otherwise the value is one. Character approximation on a compact torus gives weak convergence. The same argument with trigonometric polynomials shows that the error for a fixed continuous test is uniform over all its translates, since the phase factors have modulus one.

## Conditioning without an inverse local-mass loss

With L=C H^a, for every fixed prefix sum S,

    e^(-LT) W_H(S) <= W_H(Y) <= e^(LT) W_H(S).

Now sup_{p>Q} L w(p)=O_C(1) and sum_{p>Q} w(p)/p=O(1/(Q log Q)). The latter follows by partial summation over primes. Hence

    0 <= log E e^(LT) <= sum_{p>Q}(e^(Lw(p))-1)/p = O_C(1/log Q).

Independence gives E[ G |W_H(Y)-W_H(S)| ] <= E[G W_H(S)] O_C(1/log Q) for every admissible nonnegative prefix weight G. Comparing normalized expectations costs O_C(||f||_infty/log Q), including for exceptionally small observation masses. After this replacement the tail and weighted prefix are independent. Convolution and the uniform translated-test version of tail convergence prove (1). For subpower radii apply (1) first with any fixed a in (0,c_1), which eventually includes the given gate and prefix restrictions. The mass of the fully uniform component is 1-a/c_1. Let a decrease to zero after H tends to infinity. No remainder rate for the prime exponential sum at a moving exponent is needed.

## What the result tests

These are unconditional statements about the actual ordinary Euler product, including arbitrarily rare fixed-prefix assignments and local gates at every real centre. At the much finer scale 1/H^c they concern the union of all translates of a period cell inside the observation, not the mass of an individual translate. A neighbourhood of width H^-a can contain on the order of H^(c-a) periods. Neither this Haar law nor the lower bound on its uniform component divides mass among their integer labels. Consequently it does not by itself give the ordinary derivative or contradict a finite positive derivative. In particular a required imbalance for a single signed bin at 3/4 cannot be established merely by an imbalance of its folded microscopic phases at subpower localization.

Input: the fixed-polynomial-frequency incomplete prime exponential-sum lemma in runs/20261205T1649Z-derivative-gauge/prime-reciprocal-exponential-sum.md, branch W28, commit 0a680484b5e60c0265a203ccd6ed739e0f70f72b. All other bounds above are elementary consequences of Mertens' theorem, prime independence and Fourier character approximation.
