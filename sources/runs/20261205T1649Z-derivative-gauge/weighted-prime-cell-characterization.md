# A fixed weighted prime experiment characterizes the ordinary derivative

Let R_Q be the ordinary Euler ratio using independently selected primes p<=Q, with selection probability 1/p, and R its infinite counterpart. Fix any x in (0,1) and any integer A>=2. There exists a fixed finite j=j(A), disjoint prime bands and explicit nonnegative rational weights with the following property. Sample R_Q, then independently select exactly one prime from each of those bands with the weights below. Write V_Q for R_Q times their j Euler factors. For every nonnegative finite D,

    F'(x)=D  if and only if, for every rational s,
    lim_{integer Q -> infinity} Q^A Pr{x(1+s/Q)<=V_Q<x(1+s/Q+Q^-A)} = xD.   (1)

Here F is the distribution function of R. The same fixed j and weights serve every s and x. The proof gives a large j and is an asymptotic criterion rather than a fast numerical test. Only this one marked experiment is tested. At rational x every summand, normalization and interval endpoint in this test is rational. The equivalence establishes neither a positive nor a zero limit at 3/4.

## The weights

Fix delta=1/10 and M=A+3. Use the exponent gamma(delta,M)>0 from the companion prime exponential sum, uniform for subinterval cutoffs in fixed positive bands. Take j>=3 with j gamma>M+1. Choose j disjoint nondegenerate rational closed intervals [l_i,r_i] inside (0,1), for instance l_i=(2i-1)/(2j+2), r_i=2i/(2j+2), 1<=i<=j. Put c_i=(r_i-l_i)/2. On [0,c_i] use the probability density g_i(v)=(1+v)/(c_i+c_i^2/2), zero elsewhere. Set f_i(v)=(g_i*g_i)(v-l_i). This is continuous, positive in the interior of its interval, Lipschitz, and piecewise polynomial with rational coefficients. For Q/r_i<=p<=Q/l_i give p weight

    (Q/p) f_i(Q/p)/(p-1),

and divide by the sum of these weights. All bands are disjoint and above Q. The normalizer is asymptotic to 1/log Q, since the odds measure on the scaled reciprocal argument pushed forward from dp/(p log Q) is dv/(v log Q). Let f be the convolution of the j densities f_i. Its integral is one and its Fourier transform has no real zeros. Indeed, at a nonzero real frequency t, the modulus of (1+c)exp(itc)-1 is at least c, whereas that of the integral of exp(itv) on [0,c] is strictly less than c. Integration by parts gives a nonzero Fourier transform for (1+v) on [0,c]. Convolution, positive normalization and translation preserve nonvanishing on the real line.

## Fine local limit for these particular weights

Let rho_i,Q be the probability measure of Q log(p/(p-1)) with the above sampling, and let rho_Q be their convolution. Write eta=Q^(1-A). Uniformly for all real z and all fixed bounded intervals J,

    rho_Q(z+eta J)/eta = |J| f(z)+o(1).                            (2)

This also holds for moving interval lengths converging to a fixed positive value, by a sandwich. Here are the analytic details. For a Schwartz K whose smooth Fourier transform is 1 on [-1,1] and zero outside [-2,2], put W=Q^delta. Then rho_1,Q*K_W tends uniformly to f_1. One partitions W(v-z) into cells of fixed small mesh in a fixed large compact set. Each cell corresponds under Q log(p/(p-1)) to an interval of length comparable to Q^(1-delta) in the prime band. Uniform short-interval PNT at exponents strictly above 17/30 gives the required prime mass per cell. The test weight extends continuously by zero, including at both endpoints. Every unit cell has mass O(1/W) uniformly by the upper bound for a full prime interval, and the Schwartz tail is summable. Take limits in the order Q, cell mesh, compact support size. The remaining factors converge weakly to their compactly supported densities, hence rho_Q*K_W -> f uniformly. This is the coarse sampling argument of all-power-cutoff-window-mass.md, with a Lipschitz extended weight.

The sharp-subinterval exponential sum and Abel summation for the bounded-variation weights give |hat rho_i,Q(t)| << Q^-gamma for W<=|t|<=Q^M. Smooth the target interval by upper and lower compactly supported smooth functions on the fixed J scale, of integral within an arbitrarily small constant of |J|, sandwiching its indicator including either endpoint convention. For any such fixed test psi normalized at width eta, the integral of |(1-Khat(t/W)) psihat(eta*t) rhohat_Q(t)| over W<|t|<=Q^M is O(Q^(M-j gamma)). Above Q^M it is O_N(eta^-1 (eta Q^M)^(1-N)), which tends to zero for a sufficiently large fixed N. Thus the fine normalized smooth convolution converges uniformly to f times the test integral. The sandwich proves (2). Here rhohat_Q is the Fourier transform of rho_Q.

## Inverting the test

Use y=-log x, Y_Q=-log R_Q, Y=-log R and let sigma_Q be Q times the law of Q(Y_Q-y). Taking logs of the interval in (1) yields a scaled centre -Q log(1+s/Q)=-s+o(1) and scaled width eta(1+o(1)). Conditional on Y_Q, (2) shows that the expression on the left of the limit in (1) is the integral against sigma_Q of a nonnegative kernel tending uniformly to f(-s-z). These kernels have support in a fixed compact interval depending on s. The shift of the centre by o(1) is legitimate by uniform convergence and continuity of f, for any A. In particular no Taylor expansion is applied at the narrower fine width.

If all these expressions have the asserted common finite limit L, then the sigma_Q masses of every fixed compact set are bounded. Indeed, place finitely many rational shifts of a closed interval on which f is positive to cover the compact; uniform convergence bounds each test below there. Every vaguely convergent subsequence now has limit sigma with (f*sigma)(-s)=L for rational s and thus for all reals, by continuity and local finiteness. Positivity on a nondegenerate interval bounds sigma uniformly on all unit translates. It is therefore tempered. For T=sigma-(L dx), the equation is f*T=0. Since f has compact support, its Fourier transform is smooth and nowhere zero on the real line. Test the Fourier transform against any smooth compactly supported function divided by that transform. This yields T=0 as a distribution. By vague compactness all prefix tangents sigma_Q tend to L dx. Conversely, such prefix tangent convergence immediately gives all the limits in (1).

## Linear cutoff transfer in both directions

The equivalence of sigma_Q -> L dx and the derivative L of the CDF of Y at y is included for clarity. Write h=1/Q, T_Q=Y-Y_Q. It is independent of the prefix and E T_Q=O(h/log Q) by partial summation. If the full derivative is finite, then for h<=r<=r_0 the local prefix mass in the centred r-ball is O(r): force an independent tail <=h and use the full enlarged interval. For a full fine window y+hI and T_Q>epsilon h integrate the prefix mass over the translated windows. For tails t<=r_0/2 it is O_I(t+h); for larger tails use Markov's inequality. This bounds the contribution of T_Q>epsilon h by O_{I,epsilon}(h/log Q). Sandwiching on the smaller tails, using their independence, shows sigma_Q -> L dx.

Conversely, assume sigma_Q -> L dx. For any bounded full window E=y+hI and fixed epsilon>0, deletion of a selected prime p>Q costs odds 1/(p-1) and shifts Y by w(p)=log(p/(p-1))<=2h. Thus

    Pr(E, T_Q>epsilon h)
       <= (epsilon h)^-1 sum_{p>Q} w(p)/(p-1) Pr{Y in E-w(p)}
       << [epsilon log Q]^-1 Pr{|Y-y|<=C_I h}.                     (3)

At radius h apply (3) to the symmetric ball and bound the small-tail contribution by the O(h) prefix mass of the expanded ball. This gives for the full normalized symmetric mass D(h) an inequality D(h)<=C+O(1/log(1/h)) D(4h). For arbitrary small h one uses Q=floor(1/h): its reciprocal is (1+O(h))h, prefix mass on any fixed multiple is still O(h), and the same bound with 5h follows. Downward induction on fixed-ratio shells gives bounded D for all small h. Now (3) gives o(h). Sandwich the full probabilities between the prefix probabilities with endpoints displaced by at most epsilon h, using independence and Pr(T_Q<=epsilon h)->1 for the lower bound. Let epsilon tend to zero to obtain the full derivative L. Monotonicity and comparability of consecutive reciprocal integers justify arbitrary h, also for testing general compact intervals.

Finally, the decreasing change of coordinates R=exp(-Y) gives F'(x)=L/x. This proves (1).

Analytic input on the W28 branch: runs/20261205T1649Z-derivative-gauge/prime-reciprocal-exponential-sum.md and all-power-cutoff-window-mass.md at 0a680484b5e60c0265a203ccd6ed739e0f70f72b. For the quoted short-interval prime number theorem see L. Guth and J. Maynard, New large value estimates for Dirichlet polynomials, Ann. of Math. 203 (2026), 623-675 (https://annals.math.princeton.edu/2026/203-2/p06).
