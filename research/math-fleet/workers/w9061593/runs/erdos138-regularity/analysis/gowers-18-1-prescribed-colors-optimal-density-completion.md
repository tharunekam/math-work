# Completing the actual coloring at the closest possible cyclic density

Write G=Z/pZ, I=[1,M], R⊆I, δ=|R|/M and F=1_R−δ1_I as in the registered signed child. Suppose 2M<p and s≥2, put m=2^s and n=p−M. There are actual subsets A of G whose restriction to I is exactly R, whose size is a nearest integer to pδ, and whose globally balanced indicator approximates F in the full U^s norm and on all ordinary APs simultaneously. The previous arbitrary sign samples at 966fc9ef were sufficient for the paper bound. This stronger completion keeps the entire prescribed physical coloring and controls the uniformity of the error itself.

Choose T to be a nearest integer to nδ, so 0≤T≤n. Choose B uniformly among the T-element subsets of O=G∖I, and set A=R∪B. Write a=T/n, ε=T−nδ, δ_A=|A|/p, N=(1_B−a)1_O and f_A=1_A−δ_A. Every sample has A∩I=R, δ_A−δ=ε/p and

    f_A−F=N+ε(1_O/n−1_G/p).

The deterministic drift is at most 1/p in sup norm, because n≥p/2 and |ε|≤1/2. In particular A has optimal global cardinality even when δM is integral but δp is not.

## Uniformity of all exterior errors

Write C_s(N)=||N||_{U^s}^m. This is nonnegative by the Gowers–Cauchy–Schwarz inequality (or write out the last increment as an average of squares). On an actual x,h cube, two distinct corners coincide with probability 1/p in the uniform direction vector, because their difference has at least one coefficient ±1. The proportion of cubes with any repeated corner is at most m(m−1)/(2p). On those cubes the contribution has modulus at most 1. On a distinct-vertex cube meeting I, the entire N-product vanishes.

On a distinct cube lying entirely in O, the m sampled binary site values have the distribution of a sample without replacement from n labeled population elements, T ones and n−T zeroes. Couple to m independent uniform draws of population labels: if the labels are all distinct, their conditional ordered law is the law without replacement, and otherwise resample a uniform distinct tuple. The unrestricted product of the centered numerical values has mean zero for m>0. The difference of the products has modulus at most 2, and the label repetition probability is at most m(m−1)/(2n). Consequently

    0 ≤ E_B C_s(N) ≤ m(m−1)/(2p) + m(m−1)/n ≤ 5m(m−1)/(2p).

If m>n there are no all-exterior injective cubes; the same bound holds directly. For every λ>0, Markov gives probability at most 5m²/(2p λ^m) of ||N||_{U^s}>λ. On the complementary event the standard Gowers triangle inequality, monotonicity in the order, and the sup-norm bound yield

    ||f_A−F||_{U^j} ≤ λ+1/p for every 2≤j≤s.

This estimates an actual uniformity norm of the whole error, so it also controls correlations against every bounded Cartesian family of cube test functions with their corresponding Gowers–Cauchy–Schwarz normalization. There is no independence or distinctness hypothesis on those later test functions.

## Ordinary APs and transfer

For any nonempty Q, the random part of its discrepancy is the centered sum of |Q∩O| draws without replacement from a fixed zero-one population. The usual Hoeffding bound for sampling without replacement (Hoeffding 1963, Theorem 4 and the bounded-variable exponential bound) gives, when |Q∩O|>0,

    P(|Σ_Q N|>6√(|Q| log p)) ≤ 2p^(−72).

The empty intersection gives zero. At most p³ ordinary progressions occur. Except on a set of probability at most 2p^(−69), simultaneously for every one of them,

    |Σ_Q(f_A−F)| ≤ 6√(|Q| log p) + |Q|/p.

In particular every AP partition with c cells, including a partition chosen after seeing A, has total discrepancy error at most 6√(c p log p)+1.

At the exact registered finite inputs use λ=η/4, α=(η/8)^m and θ as in 966fc9ef. Its established inequalities m≤θ⁻¹, p≥θ⁻⁸ and λ^m≥α≥64θ give 5m²/(2pλ^m)≤5θ^5/128. The AP error probability is also <1/4, hence the two events occur together. Since 1/p≤η/8 from the same inequalities, ||F||_{U^s}≥η gives ||f_A||_{U^s}≥5η/8; in particular C_s(f_A)>(η/2)^m. This input to Gowers, GAFA (2001), Theorem 18.1 is a genuine extension of the original red set. Its normalized partition discrepancy is now transferred with coefficient one and no empirical global-centering loss. Apply the paper theorem at α=(η/8)^m or the larger (η/2)^m; the earlier geometric clipping and short-cell count are unchanged as inequalities and give the registered signed partition. This is a written argument dependent on the published analytic theorem and standard Gowers norm properties.

Sources: W. T. Gowers, *A new proof of Szemerédi's theorem*, https://www.cs.umd.edu/users/gasarch/TOPICS/vdw/sz-thm-gowers-proof.pdf ; J. Wolf, *Arithmetic and polynomial progressions in the primes*, §2 and its Gowers–Cauchy–Schwarz inequality, https://www.numdam.org/item/AST_2013__352__389_0.pdf ; W. Hoeffding, *Probability inequalities for sums of bounded random variables*, §6, https://www.cs.rpi.edu/academics/courses/spring06/random/hoefding.pdf .
