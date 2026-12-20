# Entropy at individual prime observations

Let I be an interval of H consecutive integers. Independently choose one uniformly random residue class at each prime, let S be the labelled sites still present after all primes up to H, and observe the sets of sites left at any finite sequence of cutoffs above H. Write V(y)=∏_{p≤y}(1−1/p), B=H/log H, and K for the largest admissible cardinality in I. The classical upper bound K=O(B) and the elementary lower bound K≥(1−o(1))B suffice. More explicitly take the primes between H and 2H: the translated set is admissible since those primes omit zero modulo every p≤H, and for p>H the cardinality is smaller than p.

## A uniform formula over all finite observation schedules

A single labelled survivor at H can disappear in one of the successive time bands, or survive the final cutoff. Let π be its exact categorical distribution, obtained by multiplying 1−1/p over the relevant bands. For every finite schedule, including schedules depending arbitrarily on H, the joint Shannon entropy satisfies

    Ent(observed sets) = H V(H) Ent(π) + o(B).

The additive error is uniform in the number of observations and their final cutoff. In particular, observing the state after every prime between H and H^A, fixed A>1, gives

    Ent = (exp(−γ) log A + o(1)) H

in natural units. If instead the last prime is bounded by bH with fixed b>1, every-prime observation gives (exp(−γ) log b + o(1)) B.

Condition first on the full labelled S, of size T. For the reference process give the T labels independently distributed first-death primes with the true single-label law. Given a genuine prior history with j survivors, the true next update kills each particular remaining site with probability 1/p, and kills none with probability 1−j/p. Distinct sites in I represent distinct classes at p>H. The reference update independently kills each survivor with probability 1/p. The divergence D(true||reference) for this update is

    k(j,p) = (1−j/p)log(1−j/p) − j(1−1/p)log(1−1/p)
           = Σ_{l≥2} (j^l−j) / [l(l−1)p^l].

The KL chain rule over prime updates shows exact additivity of their expected k(j,p). Since j≤K=O(H/log H), this gives at most O(T² Σ_{p>H}p⁻²)=O(T²/(H log H)) throughout the complete history. A deterministic choice of observation times can only reduce this divergence. For each individual old label both laws still have categorical distribution π; the divergence to the independent product is exactly the conditional entropy loss T Ent(π)−Ent(observations|S=s).

Write S_u for the labelled stock at u=H/log²H. Its entropy is ≤Σ_{p≤u}log p=O(u). Conditional on S_u, each of its |S_u| labels is deleted by time H with probability δ=1−V(H)/V(u)=O(log log H/log H). Using the entropy bound by the sum of the single-label entropies gives Ent(S)≤O(u)+H V(u) h(δ)=O(B(log log H)²/log H), with the ordinary effective Mertens estimate. Finally E T=HV(H), and 0≤Ent(observations)−Ent(observations|S)≤Ent(S). These two bounds yield the stated uniform additive error, independently of the size of the entropy Ent(π) itself.

At full prime resolution the one-label mass for a first death at p is f_p=V(p−)/(pV(H)), and the terminal mass is V(z)/V(H). For H<p≤H^A, log(1/f_p)=log p+O_A(1), uniformly. The sum of f_p log p is (1+o(1))log H·Σ_{H<p≤H^A}1/p=(log A+o(1))log H. For p in (H,bH], the ratio V(p−)/V(H)=1+O_b(1/log H); prime number theorem summation gives Σ(log p)/p=log b+o(1). The terminal entropy term then tends to zero, giving the fixed-ratio formula.

One can optimize growing schedules explicitly. Each individual first-death atom is ≤1/H; the full eventual death distribution has no jump larger than this and has no mass at infinity. Choosing cutoffs at successive 1/(m+1)-quantiles yields all m+1 category probabilities within 2/H of 1/(m+1). When m=o(H) these are nonempty; Taylor expansion of relative entropy to uniform gives Ent(π)=log(m+1)−O((m/H)²). This approaches the maximum H V(H) log(m+1) to absolute error o(B). For fixed m the leading cutoffs are H^((m+1)/(m+1−i)), as in the fixed-schedule paper.

## Size of the genuine dependence penalty

There is a finer asymptotic for observing every prime beginning immediately after H. It concerns the entropy conditional on the initial labelled stock and does not include Ent(S). Suppose z/H→b with 1<b≤∞. With 1/∞=0,

    E[T] Ent(π_full) − Ent(full labelled observations | S)
        ~ (exp(−2γ)/2)(1−1/b) H/(log H)^3.

On a fixed range H<p≤cH, let J_p be the true stock immediately before p. The Montgomery–Vaughan reduced-residue variance estimate gives Var(J_p)=O(H V(p−)). Its mean is H V(p−)=(exp(−γ)+o(1))B uniformly there. Consequently E[J_p(J_p−1)]=(exp(−2γ)+o(1)) B². The series above starts at J_p(J_p−1)/(2p²); for J_p≥2 its relative remainder is O(K/H)=o(1), while for J_p≤1 it vanishes identically. The prime number theorem gives Σ_{H<p≤cH}p⁻²=(1−1/c+o(1))/(H log H). If b=∞, the residual tail beyond cH is at most O(K²/(cH log(cH))); take c→∞ after the large-H limit. If b is finite, squeeze by two constants approaching b. The unrestricted single-site time distributions are identical throughout. This quantifies the information lost because one prime cannot kill two different old labels simultaneously.

## Uniform sampling of admissible subsets

Let U be uniform on all admissible subsets of I. Let μ_z be the actual primorial law at cutoff z≥H (so every output is admissible). Uniformly over these cutoffs, their total variation distance tends to one. In fact, for every ε>0 and all sufficiently large H there is a set of outcomes of μ_z-probability 1−o(1) and cardinality at most exp((exp(−γ)log 2+ε)B), whereas the admissible family has size at least 2^K. This follows by the one-observation equipartition result in PRIMORIAL-ENTROPY.md on every subsequence with log z/log H tending to an extended real limit (including endpoints by Markov's inequality on the information). Compactness yields the uniform claim. Under U the displayed set therefore has exponentially small probability in B.

At the square cutoff the contrast can also be measured by directional relative entropies. The finite-cutoff counting theorem gives log |supp U|=K log 2+o(K) and the least μ mass there is exp(−K log 2+o(K)). Thus D(U||μ)=o(K), while D(μ||U)=(K−exp(−γ)B)log 2+o(K). Moreover the information −log μ(D)/K of a U-typical pattern converges in probability to log 2: use the uniform upper bound for the information and Markov applied to the mean under U of μ(D), equal to 1/|supp U|.

The quantitative dependence penalty, linear prime-resolution law, and sampling assertions are mathematical deductions. The accompanying small computations compare exact integer history counts and report numerical entropy evaluations, without formalizing the analytic inputs. The primary variance reference is H. L. Montgomery and R. C. Vaughan, *On the distribution of reduced residues*, Annals of Mathematics 123 (1986), 311–333. The random residue class model also appears in W. Banks, K. Ford and T. Tao, *Large prime gaps and probabilistic models*, Inventiones Mathematicae 223 (2021), 737–783. All assertions concern finite windows of a random CRT phase; the extremal order of Y remains open.
