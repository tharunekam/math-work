# Square-root logarithmic convergence in the finite modular White bound

Worker w34, Erdos 241. Let A be a strong B3 subset of [1,N] of positive cardinality m. Let E_q(A) count ordered quadruples a+b=c+d modulo q. Write c for the infimum of the quartic Fourier energy of a probability on [-1/2,1/2]. For delta=qm/N tending to zero, uniformly in the finite integer sets and positive moduli,

    E_q(A) <= [2/c + O(sqrt(delta) log(2/delta))] N m / q.              (1)

At q=1 this strengthens the additive remainder on the original cardinality upper bound to

    m <= (2N/c)^(1/3) + O(log(2N)).                                    (2)

If the number of distinct ordered label pairs congruent modulo q is at most K m, the error in (1) is O_K(sqrt(delta)). This applies for almost all q in dyadic ranges well above m and below N/m as detailed below. The coefficient-one interval asymptotic remains open.

Yi Yu's December 1, 2026 primary manuscript proves the leading constant 2/c with error O(delta^(1/4)); the worker's prior RESEARCH_MODULAR_CUBE_RATE.md derives a cubic-root error by box smoothing and Cauchy-Schwarz. The refinement below uses the Fourier tail of the scalar minimizer and the quantitative full-group fourth-power remainder proved in RESEARCH_MODULAR_SPATIAL_MOMENTS.md. The proof concerns the same finite modular energy, including repetitions. No literature-wide priority claim is made. Primary December 1 source: https://zenodo.org/records/24732468/files/ext_erdosproblems_241_erdos_241_sc_ext1.tex?download=1

## The scalar minimizer has bounded square spectrum on each dyadic annulus

A minimizer gamma among probabilities on I=[-1/2,1/2] exists by weak compactness and Fourier Fatou. Write G for its Fourier transform with phase exp(-2 pi i t x) and I_4(mu)=integral |mu-hat|^4. The compact measure infimum agrees with the density infimum by contraction and short smoothing. The constant satisfies 1/2<=c<=2/3 by Cauchy-Schwarz on the support of the autoconvolution and the uniform trial.

Let U be uniform on I and put B(t)=sin(pi t)/(pi t), with B(0)=1. For integer or real R>=1 set z=1/(1+R). If X has law gamma, the independent variable (1-z)X+zU still has a probability law supported on I. Minimality and change of variables yield

    integral |G(t)|^4 [1-|B(t/R)|^4] dt <= c z.

On |t|>=R the bracket is at least 1-pi^(-4). In particular integral_(|t|>=R) |G|^4 <= 2c/R. Therefore each two-sided dyadic band 2^j<=|t|<2^(j+1), j>=0, has integral of |G|^2 at most 2 sqrt(c), by Cauchy-Schwarz. For 0<h<=1, define K(h)=integral |G(t)|^2 |B(ht)|^2 dt. Summing the bands through 1/h and then a geometric series using |B(ht)|<=1/(pi h |t|) gives

    K(h) <= C log(2/h).                                                 (3)

This estimate uses no assumption about smoothness of the exact minimizer.

## Finite smoothing and the error term before choosing H

Take any positive multiple H of q. Put L=N-1+H and h=H/L. In the product of Z/q and the real line, retain each label's residue and add independently to its real position the uniform distribution on an interval of length H. Center and divide that real coordinate by L so the resulting measures f_r, normalized by total mass m, are supported on I. Their masses are rho_r. For every character chi of Z/q write f_chi=sum_r chi(r) f_r and b_chi=sum_r chi(r) rho_r. Set

    S_k = sum_chi |b_chi|^k,   J=sum_chi I_4(f_chi),   d=J-c S_4.

The sums over characters here are unnormalized. In particular S_4=q E_q(A)/m^4. The fourth-power remainder from RESEARCH_MODULAR_SPATIAL_MOMENTS.md, taken at parameter a=0, gives d>=0 and

    sum_chi I_4(f_chi-b_chi gamma) <= 3 d.                              (4)

This positivity requires a group-summed first variation. The measures f_r are nonnegative; an individual complex f_chi does not have to be an admissible scalar competitor.

For clarity, the signed box inequality has the following exact units. In the original unscaled line let E be the total squared convolution norm of the unnormalized smoothed labels, in counting measure on Z/q. Then J=q L E/m^4. Let U_H be the centered box of mass one, let psi=U_H*U_H*tilde(U_H)*tilde(U_H), and put

    D=sum_{a,b in A, a=b mod q} psi(a-b)
      = m^2/(q L) sum_chi integral |f_chi-hat(t)|^2 |B(ht)|^2 dt.        (5)

The character orthogonality factor is 1/q, the real Fourier scaling contributes 1/L, and one box is already included in each f_chi. The exact signed triple multiplicity g(x)<=2+(2m-2)1_A(x) yields E<=2m/q+(2m-2)D as in RESEARCH_MODULAR_CUBE_RATE.md: write each ordered four-term tuple as a signed triple and one label, retain the matching residues, and use sum_j psi(jq)=1/q (H a multiple of q). Multiplying through gives

    c S_4 + d <= 2L/m^3
       + [2(m-1)/m^2] sum_chi integral |f_chi-hat(t)|^2 |B(ht)|^2 dt.    (6)

Split f_chi into b_chi gamma and its remainder in the last integral. Using |u+v|^2<=2|u|^2+2|v|^2, (4), and integral |B(ht)|^4=2/(3h) gives

    sum_chi integral |f_chi-hat(t)|^2 |B(ht)|^2 dt
         <= 2 S_2 K(h) + 2 sqrt(2 q d / h).                             (7)

Indeed Cauchy-Schwarz in frequency bounds each remainder integral by the square root of its I_4 times sqrt(2/(3h)), followed by Cauchy-Schwarz over the q characters. Put lambda=m^3/N, Y=c lambda S_4, Z=lambda d. Since S_2<=sqrt(q S_4), (6)-(7) imply the explicit scalar estimate

    Y+Z <= 2L/N + 4 K(h) sqrt(delta/c) sqrt(Y)
                  + 4 sqrt(2 delta/h) sqrt(Z).

Complete the square in sqrt(Z), obtaining

    Y <= 2L/N + 8 delta/h + 4 K(h) sqrt(delta/c) sqrt(Y).               (8)

For 0<delta<=1/4 take H=q ceil(sqrt(Nqm)/q). Then sqrt(delta)<=H/N<=sqrt(delta)+delta since m>=1. Thus L/N<=1+sqrt(delta)+delta, and h is comparable to sqrt(delta) (if N=1 the indicated small-delta range is empty). The constant terms on the right of (8) are bounded and sqrt(delta) log(2/delta) is bounded; solving the quadratic first gives Y=O(1). Substitute that bound back into (8) and use (3). The result is Y<=2+O(sqrt(delta) log(2/delta)), which is (1). Conditional density lower bounds are unnecessary.

For (2) take q=1 so E_1(A)=m^4. The elementary interval B3 packing estimate m=O(N^(1/3)) follows for example by injecting unordered triples with repetition into [3,3N]. Thus delta=m/N is uniformly small for N large. Multiplication of (1) by N yields m^3 <= 2N/c + O(N^(2/3) log(2N)). Factoring the difference of cubes and using (2N/c)^(2/3) in the positive denominator gives (2). The numerical leading constant can be bounded by any certified lower bound on c, with the additive error unchanged.

## Direct congruent differences and almost-all moduli

Let C_q count ordered pairs of distinct labels congruent modulo q. The nonnegative kernel in (5) satisfies psi(t)<=psi(0)=2/(3H) by Cauchy-Schwarz on the box pair convolution. Hence D<=2(m+C_q)/(3H). Inserting this directly into the unscaled signed inequality and using J>=c S_4 gives, for every positive H divisible by q,

    c q E_q(A)/(Nm) <= (2L/N)[1+2q(m-1)(m+C_q)/(3mH)].                (9)

If C_q<=K m, the same H as in (8) yields a right hand side of 2+O_K(sqrt(delta)) without a logarithm. This improvement does not require closeness to the minimizing spatial profile.

For Q>=1, sum C_q over Q<=q<=2Q. Each ordered unequal pair contributes at most the number of positive divisors of its nonzero absolute difference, so the sum is at most m^2 max_{1<=n<=N} tau(n). The elementary divisor bound tau(n)=O_epsilon(n^epsilon) then gives C_q<=m for all but O_epsilon(m N^epsilon) moduli in that range. Thus, for fixed eta>0 and m N^eta<=Q=o(N/m), the proportion of exceptions tends to zero by choosing epsilon<eta. Equations (1) and (9) make separate statements for all moduli and for this denser collection of moduli.
