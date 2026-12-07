# Conditional multiplicities of short primorial words

Fix an integer L≥2 and a primorial P(x) with x≥L. Prescribe any set D of k integer offsets in [0,L] and any one excluded class at each prime p≤L, compatible with every mark in D. Sample the later excluded classes uniformly and independently conditional on preserving D. Equivalently this is the uniform law on CRT lifts of the fixed early phase which preserve D. Let n be the number of *unmarked* sites surviving the early rows. Let W be their number surviving all rows.

## Exact finite law

For each integer r with 0≤r≤n,

    E[(W)_r] = (n)_r ∏_{L<p≤x} (1−r/(p−k)).

The falling factorial (z)_r counts ordered lists of r distinct sites. Each p>L has L+1 distinct offsets in its residue classes. Conditional on D surviving, its forbidden class has p−k equiprobable choices; exactly r of these hit a particular ordered r-tuple of unmarked sites. The Chinese remainder theorem makes choices at distinct primes independent. All factorial moments up to n determine the complete finite law. In particular it depends on the early phase and D only through (n,k). The statement includes D empty and W=0 deterministically if n=0.

Write A=∏_{L<p≤x}(1−1/(p−k)) and λ=nA. For n≥2 put B=∏(1−2/(p−k)). Then Var(W)=nA(1−A)+n(n−1)(B−A²). The finite stock n+k fits in one parity class, so k≤⌈(L+1)/2⌉ and denominators p−k≥2 whenever n≥2.

## Conditional Poisson approximation

For λ>0, the total-variation distance between W and a Poisson variable of mean λ is at most

    (1−e^(−λ)) A [1+(n−1)(1−∏_{L<p≤x}(1−1/(p−k−1)²))].

When n=1 only the first term is needed. To couple the original experiment to its conditional law given survivor i, redraw, independently, each prime's class that hits i uniformly from the other permitted classes. No other site which was previously removed becomes a survivor. Choosing the conditioned index uniformly therefore gives W*≤W+1 for the size-biased law W*. The standard Stein–Chen coupling bound is (1−e^(−λ))(1−Var(W)/λ). Insert the two exact moments above. See Fraser Daly, *The Stein–Chen Method*, Theorem 4.12, [author's notes](https://www.macs.hw.ac.uk/~fd78/Daly_SteinCoupling.pdf). Barbour, Holst and Janson's *Poisson Approximation* develops negative relation and occupancy applications.

For L≥6 parity gives p−k−1≥p/3 for every p>L. The elementary bound 1−∏(1−a_i)≤Σa_i and Σ_{m>L}m⁻²≤1/L show, for all feasible early vectors and all compatible D,

    d_TV(W,Poisson(nA)) ≤ 11 A.

For the bounded lengths 2≤L<6 one may enlarge the absolute constant, or use the exact finite bound. As A≤∏_{L<p≤x}(1−1/p)≪log(2L)/log(2x) by Mertens, this gives uniform convergence in total variation for all schedules L=x^o(1). The Poisson mean may vary with the early phase, and may itself diverge. Conditional Poisson laws can mix when early phases are averaged.

There is also a stronger relative statement for small windows. The *entire* early stock is an admissible tuple: each p≤L has its fixed forbidden class, and every p>L has more residue classes than the stock by parity. The classical upper-bound sieve therefore gives n+k≪L/log(2L). For the equivalent admissible-tuple diameter bound see D.H.J. Polymath, *New equidistribution estimates of Zhang type*, Section 3.9; see also Andrew Sutherland's [admissible tuple notes](https://math.mit.edu/~drew/PrimeGapsOberwolfach3.pdf). It follows that λ≪L/log(2x) uniformly, independent of k. Thus:

* For L=o(log x), all but O(L/log x) of lifts already preserving D have exactly the prescribed stock D in that window, uniformly even after fixing the entire compatible early phase.
* For L=O(log x), the fraction of these lifts having exactly D is exp(−nA)+o(1), uniformly. Since λ is bounded this also gives a relative asymptotic. If early phases are allowed to vary, average exp(−nA) under their conditional distribution; there need not be a common λ.
* The upper bound on the fraction containing extra units follows directly from Markov's inequality and hence does not require the Poisson approximation.

When 0,L belong to D, having exactly this set in the window specifies the complete consecutive gap word. The probability formulas count cyclic translates. Restricting to translate windows contained in the ordinary first period loses at most L starts, an additive correction.

Holt and Rudd prove existence and limiting relative multiplicities of every fixed even gap in the cyclic primorial sieve. [*On Polignac's Conjecture*, Theorem 3.1](https://arxiv.org/abs/1402.1970). Broader unconditional spacing laws for reduced residues go back to Hooley. Pintz treats averages of singular series on adjoining a shift in a different regime. [*On the singular series in the prime k-tuple conjecture*](https://arxiv.org/abs/1004.1084). The formulas here condition on an entire prescribed segment of prime rows and on a prescribed finite set of protected offsets. We make no priority claim. These are written deductions with an exhaustive finite replay, with the true Θ-growth of Y still open.

The accompanying program enumerates all 30,030 actual translates independently at each integer width 2 through 10. Across 4,600 compatible early-phase/mark-set choices it checks 10,419 exact integer factorial identities, and checks the numerical total-variation inequality for the 3,686 laws of positive mean.
