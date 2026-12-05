# Rational split quotients and exact finite transport

## Which original models can give different fully split targets?

For F(x)=(1+ax)(1+bx)(1+cx) put X=abc x, Y=abc y. The monic model is Y²=(X+bc)(X+ac)(X+ab). At a branch e translate u=X−e, so Y²=u(u²+Au+B) with B=f′(e). Quotienting by (e,0) gives the classical degree-two map

    v=u+A+B/u,    w=Y(1−B/u²),
    w²=v[v²−2Av+(A²−4B)].

All three target branches are rational if and only if B is a rational square. Indeed they are 0,A±2√B. A middle branch gives negative B; the two extremal B are bc(b−a)(c−a) and ab(c−a)(c−b).

Suppose none of the three locally defined quotients splits. Each neighbor then has exactly one nonzero rational 2-torsion point, whose quotient is the dual map. Consequently no non-backtracking chain of rational 2-isogenies starting at E can reach a new split curve. If E has no rational 3-isogeny either, the full Q-isogeny class contains no different split curve. Here is why odd primes besides 3 cannot intervene. For any odd prime p and rational p-kernel on E, pass along a degree-two neighbor E₁ to E by the dual. Transfer the p-kernel to E₁ using the original isogeny. After E₁→E choose an outgoing 2-isogeny with kernel different from the image of E₁[2]. The composite E₁→E→E₂ has cyclic kernel of order four (a noncyclic degree-four kernel would contain all E₁[2]). Together with the coprime rational p-kernel this gives a rational cyclic 4p-isogeny on E₁. The classification of rational cyclic isogeny degrees allows only p=3 in this case. If a path starts with powers of 2 before an odd step, the odd kernel transfers backwards along these 2-isogenies. General rational isogenies factor through multiplication maps and cyclic isogenies: over the algebraic closure a noncyclic kernel of type Z/d × Z/(de) contains all E[d], and the remaining quotient kernel is rational cyclic.

For a monic split cubic f=X³+AX²+BX+C, a rational 3-kernel exists exactly when ψ₃=2ff″−f′² has a rational root (the nonzero kernel points are negatives with identical abscissa). Its leading coefficient is 3, so absence of a root modulo one prime p≠3 suffices. All 210 archived materialized coefficient triples fail both extremal square tests and have such a prime p≤67. For (5,24,3749) the two positive derivatives are 6,400,532,736 and 1,673,568,000. The supplemental published-model packet covers the six coefficients beyond the earlier set of five-mark models.

The degree list used here is Theorem 4.6 in Garen Chiloyan and Álvaro Lozano-Robledo, *A classification of isogeny-torsion graphs of Q-isogeny classes of elliptic curves*, Trans. London Math. Soc. (2021), https://doi.org/10.1112/tlm3.12024 .

## Sadowski's entire positive Pell family

For a=1,b=12t+7,c=12t²+19t+8=1+b(t+1), s²=33t²+46t+17 and t>0, write each positive integer as its positive squarefree factor times a square.

The largest-branch derivative, divided by b², is (t+1)(3t+1)(4t+1). The last two factors are coprime; their gcds with the first divide 2 and 3 respectively. A square product forces the squarefree classes of the three factors to be (ef,e,f) with e∈{1,2}, f∈{1,3}. Requiring the indicated three classes and the Pell square gives no t residue: for (e,f)=(1,1),(1,3),(2,1),(2,3) the respective obstructing moduli are 9,4,8,4.

For the smallest derivative, dividing by b² gives 6(t+1)(2t+1)c. The first positive factor t+1 is coprime to the other two, since c(−1)=1. The gcd of 2t+1 and c divides 3, since 2c=(2t+1)(12t+13)+3. The first two squarefree classes therefore satisfy d∈{1,2,3,6} and e∈{1,3} (2t+1 is odd); the class of c must equal the squarefree part of 6de. In lexicographic order of d,e the same local residue test gives contradictions modulo 9,4,4,8,8,4,4,64. The middle derivative is negative. These are all integers t>0, without a bound on s or t. No new fully split curve follows from any non-backtracking rational 2-isogeny chain on this family. General odd-degree isogenies are not ruled out for every t by this particular argument.

## Actual split targets from the signature input

The distinct input from the W10 signature experiment supplied 6,292 primitive source triples with at least two ordinary positive marks. All derivative tests gave 20 split kernels. We excluded the previously transported exact sources (1,280,1121) and (3,10,253), then restricted to targets whose j-invariant denominator has product of distinct odd prime divisors greater than 500,000. Negative valuation of j forces bad reduction, so these 13 selected targets lie outside the historical Cremona conductor <500,000 region. This finite source/transport selection differs from the old seven Elkies parameter fibers and two specific quotient runs; no claim of an exhaustive world-data search is made.

For each selected true isogeny the program transported 0 and all recorded source inputs, retaining collisions explicitly. On the target it formed all signed combinations of L1 norm at most 4, up to joint negation, with four rational 2-torsion translates. It also tested reduced target coordinates n/d² with 1≤d≤4 and n within 1024 of any branch times d². Every eligible point contributes its full torsion-abscissa orbit. Up to three new orbit representatives were adjoined to the original images for a further L1≤3 search. All 13 runs contained 1,287 distinct finite abscissas counted per target. On (70,117,187) the additional directly found independent-from-the-finite-pool coordinates included 289 and 961/4; their infinite group independence was not tested.

The exact previously archived normalizer (Git blob 208efcbfc521a7ccbb188249b193fa14e0c096b6) tested all four branch poles and both orientations. It found no six-point candidate. Only the targets from (21,55,9316) and (70,117,187) had even a necessary pairwise gcd edge; full normalization of every such edge still yielded no compatible pair of positive integral square inputs. There were no skipped large intervals. The independent arithmetic program rechecked all domain/source points used for transport, the dual square condition and 3-kernel obstructions, the twelve local residue bounds, and the known five-mark positive normalizer control. It produced no new solution to MO511399.

The exact j-invariant overlap check compares all thirteen targets with the 536+2+25 archived Rubinstein rows and the seven explicitly generated Elkies quotients at parameters 2 through 8. There are zero matches in either collection (overlap.json), complementing the conductor-based exclusion of the Cremona corpus.
