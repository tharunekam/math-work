# Prime marks inside a shrinking window at a proposed positive derivative

Let Y=Σₚ Bₚ log(p/(p−1)), with independent Bₚ of mean 1/p. Let μ be its law. Assume the distribution of Y has a finite positive ordinary derivative L at an interior ordinate y. For the original ratio X=exp(−Y), a positive finite derivative at x is equivalent to this hypothesis at y=−log x, with L=xF′(x).

Let h↓0, H=1/h and let I be a bounded interval of positive length. Condition on Y∈y+hI. On each compact subset of (30/43,∞), the observed marks

    Σₚ Bₚ δ_{log p/log H}

converge in distribution to a Poisson point process with intensity du/u. Jointly, (Y−y)/h converges to the uniform law on I, independently of the limiting process. In particular, prescribing counts in finitely many disjoint exponent bands has its usual strictly positive Poisson probability inside *each* fixed subwindow, including the event that every prescribed band is empty. This statement concerns log-scale bands; no conditional law for individual, specified primes is asserted.

## The prime sum with all other shifts fixed

Write w(p)=log(p/(p−1)) and a(p)=1/(p−1). Fix 30/43<a<b<1, bounded I, a constant K, and λ=1 or 2. Let H^a≤A≤V≤H^b and 0≤S≤K/V. Uniformly over these cutoffs and shifts,

    Σ_{A<p≤V} a(p) μ(y+hI−S−λw(p))
        = L|I|h log(log V/log A)+o(h).                          (1)

To see this, integrate first in z against μ and set t=y−S−z. Away from cutoff endpoints the primes to count have λw(p)∈t+hI, with p close to λ/t. Their interval has length (1+o(1))|I|h p²/λ uniformly, and their weights are (1+o(1))/p. Since 2−1/a>17/30, the interval length has a fixed power margin above p^(17/30). The uniform short-interval prime number theorem therefore gives the weighted kernel (1+o(1))|I|h/[t log(λ/t)]. Intervals longer than the PNT's stated upper exponent can be tiled by shorter admissible intervals; here b<1 provides a fixed upper exponent below one as well. The positive constant λ cancels. [Guth and Maynard, Corollary 1.3](https://doi.org/10.4007/annals.2026.203.2.6)

The unclipped integration interval runs from l=λw(V) to r=λw(A), allowing w to denote the same decreasing real function. The two O(h)-wide clipping bands cost O(h/log H) altogether. Near either endpoint t₀ the full prime count is O(h/(t₀ log H)), and the measure in the band is O(t₀) since S≪t₀ and the derivative at y is finite. Overlap of the two clipping bands satisfies the same bound. Within [l,r] the cumulative measure of [y−S−t,y−S] satisfies

    G(t)=L t+o(t)

uniformly, even when S is comparable to t. Both endpoints lie within O(t) of y and the error in the affine expansion at y is uniform on that set. Stieltjes integration against f(t)=1/[t log(λ/t)] compares ∫f dG to L∫f dt with error o(1), since lf(l)+rf(r)=O(1/log H) and ∫f dt is uniformly bounded. The integral is log(log V/log A)+o(1), including when V approaches A. Endpoint atoms cause no difficulty since the full law is continuous. This proves (1) with an absolute uniform error.

## Factorial moments and the deletion of marks

Take finitely many disjoint half-open bands with endpoints in (30/43,1), and nonnegative integer orders kⱼ. The product of falling factorials of observed counts expands over ordered distinct primes in their indicated bands. Fix one such tuple T. Independence gives exactly

    P(Y∈y+hI, all T selected)
      = (∏_{p∈T}a(p)) P(Y+Σ_{p∈T}w(p)∈y+hI, all T absent).

Temporarily omit the absence condition on the right. Designate the smallest tuple member p and fix all other members. Its upper cutoff V is the lesser of its band endpoint and the next smallest prime; a vacant integration interval contributes zero. The shift from the remaining members is O(k/V). Apply (1) to p. The main term equals L|I|h times the sum of its available odds, up to o(h), uniformly in the other primes, by Mertens. A strict upper endpoint at another prime may be enforced either by a real cutoff just below it or by the clipping-band bound. Summing the errors still gives o(h) because all other sums of odds on compact exponent bands are bounded uniformly in H. Counting all possibilities for the smallest tuple member recovers the distinct-tuple main term. Repeated prime tuples in the unconditioned product have total weight o(1), since every individual odd is O(H^(−a)).

For the error caused by omitting absence, sum over one member pᵢ which is actually present. Delete that mark too. The upper bound has an extra a(pᵢ)≪H^(−a) and a second copy of w(pᵢ) in the shift. Integration over the smallest prime again gives O(h) after summing tuples. If the doubled prime is smallest use λ=2 in (1); otherwise the doubled shift remains O(k/V). Thus the total omission error is o(h).

After division by μ(y+hI)∼L|I|h, every mixed factorial moment tends to the product of (log(bⱼ/aⱼ))^kⱼ. The independent Poisson vector of these means is moment-determinate, so the mixed moments imply convergence of the count vectors.

## Crossing exponent one

For any bands entirely above 1+η, every fixed tuple shift is o(h). Differentiability at y gives L|I|h+o(h) uniformly for the shifted full-law window. The same deletion argument handles tuples consisting only of these primes. For tuples including a smaller-band prime bounded away from exponent one, its inverse-prime calculation still applies; the larger primes merely add a small shift.

The conditional probability of any mark in [1−η,1+η] is O(η)+o(1), uniformly as η↓0. For H<p≤H^(1+η) each shifted interval has mass O(h) and the sum of odds is O(η)+o(1). This also treats a fixed multiplicative band around H, at cost O(h/log H) before conditioning. For H^(1−η)≤p≤cH with fixed small c, divide into dyadic bins p≈Q. In each bin t≈1/Q, and any hit allows an interval of O(h Q²) primes near 1/t. For η small this interval has length at least Q raised to an exponent strictly above 17/30, and a Brun–Titchmarsh upper bound suffices even when its length is comparable to Q. The weighted kernel in a bin is O(hQ/log H); the relevant z-mass is O(1/Q). The O(η log H+1) dyadic bins therefore cost O(η h+h/log H). Markov's inequality and then η↓0 allow bands crossing 1. The Poisson intensity of the removed slice tends to zero as well.

Count-vector convergence on intervals and bounded first moments on compact sets give the point-process convergence. Repeating the calculations with any subinterval J⊂I in the event Y∈y+hJ gives the same limiting Poisson law multiplied by |J|/|I|, proving joint independence of the normalized location.

This paper argument strengthens the single-cutoff prefix tests by allowing complete count profiles in the displayed exponent range. To exclude a positive derivative one would still have to violate a profile or the common limit at some sequence of scales. No such violation for every centre has been shown.
