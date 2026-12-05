# A power saving for atypical digit strings in every interval B3 set

Worker w34, Erdos 241. This written finite argument applies to every strong B3 subset of [1,N], including sets away from the maximum. It gives power savings for structured exceptional parts of such a set. Its sole additive input is the four-term representation bound already proved in the worker's checked Lean modules.

## Statement

Fix an integer base q>=2, a positive word length ell and a tolerance eps>0. Put n=ceil(log_q(N+1)), so that q^(n-1)<=N<q^n; pad every member of [1,N] on the left to n digit positions. For 0<=j<=n-ell choose any set R_j of ell-digit words; it can vary by position and may be chosen after A is given. Treat the word whose least significant position is j as an integer in [0,q^ell). Set p_j=|R_j|/q^ell. For a label a let

    X_j(a) = 1_{floor(a/q^j) mod q^ell belongs to R_j}.

There are constants eta>0 and C depending only on q, ell, eps such that every B3 set A in [1,N] satisfies

    #{a in A : |sum_j (X_j(a)-p_j)| > eps (n-ell+1)}
        <= C N^(1/3-eta).                                                   (1)

The estimate is uniform over the choices R_j and over the set. The finitely many N with too few digits can be absorbed into C; take eta<1/3. In particular, for growing dense arrays |A|>=c N^(1/3), almost every label has the expected overlapping frequency q^(-ell) of any specified fixed word, with a polynomially decaying exceptional fraction. Taking ell=1 and R_j to be the symbol at position j of a specified center shows that every Hamming ball of relative radius 1-1/q-eps contains at most the number in (1), uniformly in its center. For a closed ball use (1) with eps/2 to include its boundary. The same bound applies to too few matches. Thus on a dense sequence the fraction of pairs with distance outside the corresponding band is O(N^(-eta)). These are uniform statements about finite strings, and they do not assert independence of consecutive digits within a label.

## A fourth-moment estimate for any digit window

For m=|A|>0 write R4(t)=#{(a,b,c,d) in A^4:a+b-c-d=t}. B3 implies B2, so R4(0)=2m^2-m for nonempty A. For t!=0 one has R4(t)<=4m. Indeed, fix a positive coordinate a. The remaining signed-triple fiber has size at most two unless a-t belongs to A; since t!=0, Sidon difference uniqueness allows this exception for at most one a. Its fiber has size 2m-1. The same argument also proves the assertions for m=1. Counting unordered three-term sums gives m=O(N^(1/3)) with an absolute constant.

Consider a contiguous window of b>=1 digit positions starting at j>=0 with j+b<=n. Write B=q^b, L=q^j, and let pi be the probability law of floor(a/L) modulo B for a uniform member of A. Let F(h)=sum_x pi(x) exp(2 pi i hx/B), using the probability, rather than an unnormalized label count. For any four labels that contribute to the additive energy of these window digits, t=a+b'-c-d differs from a multiple of LB by at most 2(L-1). Also |t|<=2N. The number of possible integer t is at most

    (1+2(2N+2L)/(LB)) (4L+1) = O_q(N/B),

since LB<=q^n<=q(N+1), L>=1 and B<=q^n. The zero shift costs at most 2m^2, while all other shifts cost at most 4m each. Finite Fourier orthogonality therefore gives

    sum_(h mod B) |F(h)|^4 <= 2B/m^2 + C_q N/m^3.                          (2)

In particular, whenever B<=N/m this is O_q(N/m^3). Both the low and the high halves of the n-digit interval satisfy that condition for all sufficiently large N: each half has B=O_q(sqrt(N)), whereas m=O(N^(1/3)). No modular pseudorandomness assumption or limiting spatial measure is needed.

## Exponential digit-deviation estimate inside one half

Use the uniform probability normalization for Fourier coefficients of functions on a cyclic group. The probability of a label event will be bounded by integrating a nonnegative trigonometric product against pi from its half-window. For every union I of the selected ell-digit cells [r/q^ell,(r+1)/q^ell) on the circle, take a real trigonometric polynomial majorant P_I>=1_I of integral at most |I|+eps/16. Similarly majorize -1_I by a real trigonometric polynomial of integral at most -|I|+eps/16. These exist: majorize each step function by a continuous function with mean within eps/32 using short transition intervals, then uniformly approximate by a trigonometric polynomial and shift it up by its uniform error. At the finitely many cell boundaries use the larger of the adjacent values. There are finitely many sets of ell-digit cells, so the degree K, sup norm M of all centered polynomials, and the sums C0 of the 4/3 powers of the absolute Fourier coefficients of the centered polynomials can all be chosen uniform.

A half-window of b digits has modulus B=q^b. A word starting at position k relative to its low end tests the point q^v x on the circle, where x equals its half-window integer divided by B, and v=b-k-ell. Choose an integer gap g such that q^g>2K+1. Drop a fixed number of the least significant positions in this half so that K q^v/(1-q^(-g))<B/3 for all retained v. Also drop starts crossing the boundary between halves. Only O_(q,ell,eps)(1) starts are lost in total.

Split each half's starts into the g classes of v modulo g. In a class of size l the exponents v_i are separated by g. For integers |h_i|<=K the sums sum_i h_i q^v_i are all distinct modulo B: integer absolute values are <B/3 and the first differing coefficient of two sums cannot be divisible by q^g, because its nonzero absolute value is <=2K. This includes the vector of zero coefficients.

Let P_i be the appropriate upper or lower polynomial centered by its Haar integral. For 0<t<=1/(2 max(1,M)), put

    G(x)=product_i (1+t P_i(q^v_i x)).

It is positive. Because of distinctness of all coefficient frequencies, its Fourier coefficient l^(4/3) norm on Z/BZ is the product of the corresponding norms of its factors. In particular it is at most

    [1+C0 t^(4/3)]^(3l/4) <= exp(C0 l t^(4/3)).

By Fourier inversion and Holder, its expectation over the half-window digits of labels in A is at most this last quantity times [C_q N/m^3]^(1/4), using (2).

On labels satisfying an upper excursion of at least (eps/2)l on the specified class, the sum of the P_i is at least (eps/2-eps/16)l. The same holds if the lower-sign majorants are used for a lower excursion. Since log(1+z)>=z-2z^2 for |z|<=1/2, on these labels

    log G >= [(7eps/16)t-2M^2 t^2] l.

Choose t>0 so small that 2M^2 t + C0 t^(1/3) <= eps/8. Markov's inequality for G, together with the expectation bound, shows that the probability of either one-sided excursion on this class is at most

    [C_q N/m^3]^(1/4) exp(-eps t l/4).                                   (3)

All inequalities are uniform over the words allowed at each position.

## Completing the count

Once n is sufficiently large, dropping the bounded number of starts costs less than eps(n-ell+1)/2 on a putative exceptional label. A remaining absolute excursion forces a one-sided excursion of average at least eps/2 on at least one of the at most 2g half-window classes. Their nonempty sizes are all at least n/(3g) for sufficiently large n, since each half has length within one of n/2 and the dropped positions are bounded. A union bound with (3) gives an exceptional probability O((N/m^3)^(1/4) exp(-c n)) for c=c(q,ell,eps)>0. Multiplying by m and using m<=C N^(1/3) gives O(N^(1/3)exp(-c n)), as asserted. The empty A case is immediate.

For any fixed upper bound on the word length, finitely many such word-frequency conclusions hold simultaneously. The exponent here is not optimized. The proof permits the digit tests to vary arbitrarily at each position, provided they are fixed for the whole set when counting exceptions. Normal strings can still furnish a dense B3 sequence, so (1) is a necessary property of putative counterexamples, not an unconditional proof of the coefficient-one asymptotic.

Background for the Fourier budget includes Yi Yu, DOI 10.5281/zenodo.24732468, whose Section 1 concerns original low-window residue classes and sharper modular constants. The window estimate (2) above instead follows immediately from the pointwise integer R4 bound and includes high windows. The dissociated-frequency bound is shown explicitly to record the constants' dependencies and the treatment of carries. No priority claim is made.
