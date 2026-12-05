# Four exponent powers with prescribed first three sites

Every ordinary B₃ quadruple {0,1,4,t}, t>4, can be represented by four **distinct** powers of a nonreal algebraic number on a real affine line in ℂ. There are also faithful realizations in ℱ_(ℓ²) on an affine ℱ_ℓ-line for a set of rational primes ℓ of positive Dirichlet density. The finite-field generator need not be primitive. Thus five is the exact minimum number of sites for an all-field affine power-line obstruction with the prescribed opening 0,1,4, by [the five-site example](UniversalFiveLogLine.md).

More generally, for any three prescribed ordinary B₃ sites, all sufficiently large fourth exponents have such complex and finite-field realizations. Distinctness of the powers is part of both conclusions. This excludes a family of attempted universal four-site obstructions even though some of the rows cannot occur in primitive cubic charts.

## All fourth positions at 0,1,4

Write R_t(X)=(X^t−1)/(X−1). For U≥0 put

    x(U) = (U+i√(3U²+4U+4))/2.

Then x and its conjugate have sum U and product U²+U+1, making R₄(x)=R₄(conjugate(x)) real. For U>0 we have |x|>1. The arguments θ=arg x and ψ=arg(x−1) can be chosen continuously in (0,π), including at U=0. Their values there are π/2 and 3π/4, respectively; both tend to π/3 as U tends to infinity. The phase tθ−ψ therefore ranges between the two endpoint values

    (t−1)π/3,       tπ/2−3π/4.

At any two successive half-odd multiples of π strictly between those endpoints, Im R_t(x) has opposite signs. Indeed its sign is that of |x|^t sin(tθ−ψ)+sin ψ, and |x|^t>1. For t=13 the interval contains 9π/2 and 11π/2. The same two values work for t=14. For every t≥15 its length (2t−5)π/12 exceeds 2π. The intermediate value theorem supplies U>0 with Im R_t(x)=0. Distinct exponents give distinct magnitudes. The four powers lie on 1+(x−1)ℝ because R₄ and R_t are real. The potential sites 5 through 12 each cause a triple collision with 0,1,4, so all the B₃ quadruples with this opening are covered.

In fact there are at least t/6−O(1) different positive trace values for which the same real-line representation works. Take successive phase levels in order using first hitting times along the continuous path. The open intervals between those hits give different zeros. The specialized divided-difference polynomial F_t(U) in UniversalLogLineDecoder.md is nonzero since the imaginary part changes sign. Its real zeros are algebraic; thus both x and its conjugate are algebraic. Also the quotient ℚ[X]/ℚ[R₄,R_t], as a vector space, has dimension at least t/6−O(1): after extension to ℂ, evaluation at the disjoint pairs x,conjugate(x) is jointly onto by CRT, with one equality imposed on the generated subalgebra at each pair. In particular the integral slope algebra has infinite additive index for every t≥13.

## Arbitrary three anchors and sufficiently large fourth sites

Translate the three sites to {0,r,s}, and first suppose gcd(r,s)=1. Seek a nonreal arc with |x|>1, varying argument, and

    H(x)=(x^s−1)/(x^r−1) real.

If m=s−r≥2, choose the inverse branch at infinity with x approximately W exp(iπ/m) for H(x)=−W^m, W real and tending to +∞. The branch exists analytically by rescaling x=Wz and applying the implicit function theorem to the simple limiting root z=exp(iπ/m). Expanding H(x)=x^m(1+x^(−r)+o(|x|^(−r))) gives

    x = W exp(iπ/m) [1 − exp(−irπ/m) W^(−r)/m + o(W^(−r))].

The leading argument correction is nonzero, since m does not divide r. This gives a nonradial arc in the upper half-plane at |x|>1.

If s−r=1 then r≥3 for a B₃ triple after gcd reduction: r=1 gives an arithmetic progression, and r=2 gives 2+2+2=0+3+3. Let ζ=exp(2πi/r). Near the simple pole ζ of H, the inverse branch for real H(x)=M has

    x = ζ[1+(ζ−1)/(rM)+O(M^(−2))].

For M negative of sufficiently large magnitude this has |x|>1, and its argument varies because Im ζ≠0. Finally, if the original r,s have gcd d>1, take any continuous d-th root of the arc constructed for r/d,s/d. The argument still varies, and the original H is real there.

Restrict to an injective compact subarc on which |x|>1 and the arguments at its endpoints differ by δ>0. Choose continuous determinations θ=arg x and ψ=arg(x^r−1). For every sufficiently large t the endpoint difference of tθ−ψ has magnitude at least tδ−|Δψ|>2π. Successive half-odd phases force opposite signs of Im[(x^t−1)/(x^r−1)], as in the explicit opening. There are Ω_(r,s)(t) distinct complex conjugate pairs. In particular each large t yields a realization by four powers. A common exponent translation simply scales the affine line by a nonzero complex number.

The algebraicity needed for the finite-field transfer can also be seen for this general arc. Write x=u+iv with real u,v. The equations for reality of H and of (x^t−1)/(x^r−1) become polynomial equations over ℚ after clearing their nonzero denominators. Impose v≠0 and |x|²>1. This real semialgebraic system has a solution by the arc argument, hence has a solution over the real algebraic numbers by the real closed field transfer principle.

## Transfer to finite quadratic extensions

Let x be such an algebraic realization, and take a finite Galois extension of ℚ containing x and its complex conjugate. Complex conjugation is a nontrivial group element c on this extension. By Chebotarev, the unramified rational primes with Frobenius conjugate to c have positive Dirichlet density. Choose a prime over each with Frobenius exactly c. Exclude the finitely many primes dividing any relevant denominator, a difference of two of the four powers, or x−conjugate(x). Their reductions then lie in ℱ_(ℓ²) because the Frobenius has order two, and x is nonscalar since it is not fixed by that Frobenius. The two required real slope values are fixed by c, so their reductions lie in ℱ_ℓ. This proves finite-field collinearity with the four powers still distinct. The resulting density may depend on the four sites.

For the arithmetic transfer see MIT 18.785, [Chebotarev density theorem](https://math.mit.edu/classes/18.785/2015fa/LectureNotes25.pdf).
