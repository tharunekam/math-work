# Realizing every optimizer graph on a full primorial interval

The phase-count minimum from MINIMUM-OPTIMIZERS.md is attained when the rows held fixed are an actual set of prime rows, one residue at every other prime through a single cutoff, and the rank is measured on **every integer of an interval**. In particular the sharp abstract minimum is unchanged by imposing those restrictions, together with interval length smaller than each product of two released primes. The arithmetic construction applies to arbitrary finite graphs.

Fix k≥2, r≥1, and a simple graph F on k labels. Its edges specify the desired doubly owned sites. Choose \(v\ge2\) with \({v\choose2}\ge r\), and write \(N=k+v\). In every sufficiently large dyadic range \([X,2X]\) one can take k released primes from that range, an interval of \(H=O_N(X\log X)\) integers with \(H< p_i p_j\), and held residue classes for every other prime through a cutoff \(z=O_N(X\log X)\), with the following properties.

* The surviving sites before the released rows are assigned are precisely k private marks, one mark for each edge of F, and r isolated marks.
* On those marks the zero class of released prime \(p_i\) contains its private mark and all incident edge marks. Every occupied nonzero class contains one mark.
* Choosing zero in all k released primes leaves exactly r survivors. For all choices of the k residue classes at least r survive. The total number of minimizing choices is \(\sum_h i_h(F)D_r(h)\), where \(i_h(F)\) counts independent sets of h vertices.
* Along an unbounded sequence of scales one may require \(H,z=O_N(X)\); in particular all released primes are comparable to the top cutoff with constants depending only on N.

## Prime products encode the marks

Take a pool of more than \(2N^5\) primes in some interval \([P,P+L]\subset[X,2X]\), allowing a constant-factor change to X at a dyadic boundary. The prime number theorem and averaging over intervals of length \(O(N^5\log X)\) supply such a pool in every sufficiently large dyadic range. For fixed N, Maynard's bounded-gap theorem for m-tuples supplies unbounded such pools with \(L=O_N(1)\) by taking \(m>2N^5\). The latter is the only use of bounded gaps. [James Maynard, *Small gaps between primes*, Annals of Mathematics 181 (2015)](https://annals.math.princeton.edu/2015/181-1/p07).

Select distinct primes \(p_1,\ldots,p_N\) from the pool so that, for every label l and any distinct unordered pairs \(\{i,j\},\{s,t\}\subset [N]\setminus\{l\}\) of distinct labels,
\[
 (p_i-p_l)(p_j-p_l)\ne(p_s-p_l)(p_t-p_l).
\]
Each forbidden equality is a nonzero polynomial of degree at most two in the N coordinates. There are at most \(N{ {N-1\choose2}\choose 2}\) of them, plus \({N\choose2}\) linear equalities for repeated coordinates. Random independent choices from the pool avoid all of them with positive probability by the polynomial zero-count bound of Schwartz and Zippel. One can obtain the bound directly by induction on the number of variables, using at most d roots for a nonzero univariate polynomial of degree d. For sufficiently large X ensure \(2L^2<P\).

Designate k primes as released and the other v as auxiliary. Put the product \(p_i p_j\) in U for each edge ij. For each released i add \(p_i q_0\) with one common auxiliary prime \(q_0\). Finally include any r distinct products of two different auxiliary primes. Unique factorization distinguishes the sites. Modulo \(p_l\) a product not involving \(p_l\) is congruent to the corresponding product of centered differences. These signed integers have absolute value at most \(L^2\); distinct ones cannot be congruent modulo \(p_l\). The zero residue contains exactly the incident marks because each product has its two specified prime factors.

## Prescribing that full interval

Work first on \(I=[P^2,(P+L)^2]\), with \(H=2PL+L^2+1\). All marks belong to I and \(H<\min_{i\ne j}p_i p_j\) eventually. Give every prime below P the zero residue. No mark is removed. A remaining site is either prime or a product of two primes each between P and \((P+L)^2/P\le P+3L\). Indeed a site with three factors would be at least \(P^3\). There are \(O(L^2)\) such semiprimes, including squares, even on counting all ordered integer pairs in that factor range. The uniform interval upper bound for primes gives \(O(H/\log H)\) primes in I. Here \(L^2=o(H/\log H)\). The elementary upper-bound sieve in the Brun–Titchmarsh estimate suffices. [A. V. Sutherland, *Sieve theory and gaps between primes: Narrow admissible tuples*](https://math.mit.edu/~drew/PrimeGapsOberwolfach3.pdf).

Assign one distinct prime \(q\in(H,CH]\) to each remaining unmarked site n, choosing its residue \(n\bmod q\). With a fixed sufficiently large constant C, the prime number theorem supplies enough such primes. Each hits one site of I and spares every mark, since the span of I is less than H. These primes lie above all the cluster labels. For each as-yet unused prime between P and the cutoff, other than the released primes, choose any residue missing U; eventually its prime exceeds \(|U|\). This leaves exactly U before choosing the k released residues. The Chinese remainder theorem identifies every complete assignment with one translation of the ordinary unit residues modulo the full primorial. One may restrict I to the convex hull of U afterwards.

The counting is now exact on the integer interval. Releasing h designated classes reveals their h private marks, the original r isolates, and all doubly owned marks whose two labels were released. Every alternative class in a released row hits at most one of these sites. An optimal completion therefore requires an independent set of released labels and distinct target sites in the residual stock. For an independent set the latter stock has exactly r+h sites with one distinct forbidden original site for each released label. Its \(D_r(h)\) choices give the formula, including the h=0 case.

When \(r\ge2\), one may take at least four auxiliary labels, assign the smallest two and the largest two selected primes to auxiliary roles, and include those two extreme products among the r isolated marks. Then both endpoints of the convex hull survive the all-zero released assignment. At r=2 these are consecutive survivors of that full primorial translate. These are local statements about a prescribed fixed-core interval; deciding whether its span equals the globally longest primorial gap is a separate question.

## Three fully specified instances

The JSON lists **every held prime and its chosen residue**, the marked sites, all released primes, interval endpoints, and auxiliary primes. The checker first constructs the marked products and finds a small prime cluster. It then generates a complete vector by greedily covering unmarked sites while protecting the marks. A second pass scans every supplied row over the entire interval and checks the exact survivor list. Finally it enumerates every released support and all relevant distinct hits of actual nonzero residue classes.

| Released rows | Minimum survivors | Interval | Top prime | Held prime rows | Optimal assignments |
| ---: | ---: | --- | ---: | ---: | ---: |
| 7 | 2 | [11663, 25591] | 3583 | 495 | 511 |
| 7 | 3 | [4757, 11021] | 1913 | 286 | 1,082 |
| 12 | 5 | [64507, 114857] | 10337 | 1,257 | 1,632,458 |

The endpoint-protected example has only 11663 and 25591 surviving with the seven released primes set to zero. It gives a genuine gap of 13928 between consecutive wheel survivors, while attaining the sharp phase count 511 in its fixed-core fiber.

In the three-survivor example the missing-pair graph is \(K_2\sqcup K_2\sqcup K_3\). In the five-survivor example it is \(3K_2\sqcup2K_3\), with the twelve released primes from 251 through 313 listed explicitly in the artifact. The 1,632,458 count thus attains the extremum proved by HARD-CORE-MOMENTS.md on a genuine 50,351-site primorial interval.

