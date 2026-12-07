# How the Filz construction finds its primes

Filz's conjecture asks for a circular ordering of \(1,\ldots,2m\) with prime sums at every pair of neighbours. The construction starts with all \(2m\) labels available. At an intermediate stage, some labels have already been assembled into disjoint paths. Their two endpoints must eventually be joined into the circle. Write \(n\) for the number of active labels and \(k\) for the number of prescribed paths. Each move decreases \(n\). One move can increase \(k\), so the proof must also control the number of paths that the next stage inherits.

The construction presented here is the H2 proof contributed by **@kzwrx**, which credits **Vaed Prasad's finite Erdős 473 construction**. **@tharunekam** integrated H2 with the reduction and its other child in the merged Filz root. The line numbers below identify the lemmas used from that source. In particular, the sieve estimate, certified coefficient array, and finite primality table are inputs from the formal proof. [Merged source](proof.lean) · [Contribution records](canonical-input-receipt.json) · [Source and attribution](source-fidelity-and-provenance.md)

## What a prime tuple does

For an odd prime \(n<p<2n\), write
\[
 u=p-n-1,\qquad t=(2n+1-p)/2.
\]
Then \(p=n+u+1\) and \(n=u+2t\). The integer \(t\) measures how much space the move has. A second odd prime \(q>p\) gives an integer half-gap \(d=(q-p)/2\). A third prime \(r>q\) gives \(e=(r-q)/2\). The combinatorial part of the construction accepts the following arithmetic data.

| Move | Required primes and room | New state |
|---|---|---|
| Expand | \(p,q=p+2d\), with \(d>0\) and \(2k+d\le t\) | \((u+2k+2d,\ k+d)\) |
| Contract | \(p,q,r=q+2e\), with the same room, \(d\le e\) and \(2d+e\le k\) | \((u+2k,\ k-d)\) |

The prime equalities are exactly the edge sums used when the construction rearranges the paths. Consequently a short first gap is convenient for expansion, whereas a substantial first gap reduces the number of paths during contraction. The arithmetic interface is `Erdos473MatchingInduction.BigStep` (lines 1297–1315). For very small states the source supplies explicit schedules that close the circle. [Boundary construction](structural-review.md)

## A finite cover up to \(90\,953\,418\,231\,753\,380\,142\)

Call the displayed cutoff \(B\). For \(57\le n\le B\), the proof can always find three primes \(p,p+2,p+6\) such that \(n<p\) and \(\lfloor p/2\rfloor+7\le n\). This supplies enough room for the prescribed moves with at most three paths. With four or more paths the finite induction assumes \(10000k\le n\). It uses a triple that also guarantees \(10000(k-d)\le u+2k\), so the smaller state can use the same induction.

A single table entry covers many stages. The first entry, for example, gives \(79841,79843,79847\) throughout \([40000,44920]\). Here \(k\ge4\) and \(10000k\le n\) force \(k=4\). The half-gaps are \(d=1,e=2\), so \(2d+e=4\) fits exactly. Even at the lower endpoint, \(\lfloor79841/2\rfloor+2k+d=39929\le40000\). The contracted state has three paths and \(n'=79848-n\), which ranges from 34928 to 39848. Thus \(30000\le n'<n\) everywhere on this interval.

In general each entry supplies both the small triple and a triple with larger gaps when needed. If \(2d+e\le k\), its endpoint inequalities guarantee that the larger gaps fit and that the child's bound holds. For smaller \(k\ge4\), the small triple has gaps \((1,2)\) and a second endpoint inequality gives the child's bound in this case. There are 288 consecutive closed intervals from 40000 to \(B\); twelve further intervals cover 57 through 39999. The primality table contains 4,722 distinct primes. The base case establishes primality of \(2\) directly. Each of the other 4,721 rows gives a full factorization of \(p-1\) into previously certified primes and a witness with multiplicative order \(p-1\) modulo \(p\). See `Erdos473MatchingFiniteCore.one` (2151), `Erdos473CompactPratt.certify` (2199), `Erdos473MatchingPrimeDAG.certified` (7267), and `Erdos473MatchingFiniteData.covered`, `small` (7623, 7626).

For \(k=2\), expansion creates three paths. The seed table excludes \((6,3)\), so this case needs \(p>n+2\) to leave \(u+6\ge8\). Using the small triple for \(n+2\) gives the stronger bound whenever \(n+2\le B\). The only remaining even input is \(n=B\). There \(p=B+1\) would make \(p+2=B+3=5\cdot18\,190\,683\,646\,350\,676\,029\) composite, and \(p=B+2\) is even. The small triple for \(B\) therefore suffices. The resulting finite recursion expands for \(k=0,1,2\), contracts to two paths for \(k=3\), and uses the general contraction for \(k\ge4\). At \(n\le56\) it reaches the schedule table. See `PrimeCircle.smallSeed` (2077), `primeForTwo` (10601), and `finiteDescent` (10620).

## Turning factorials into a short-interval prime count

Above \(B\), the proof extracts variable gaps from a lower bound for ordinary primes. For each integer \(N\ge B\), put \(M=\lfloor33N/34\rfloor\). The needed estimate is
\[
  \theta(N)-\theta(M)>0.0127N,\qquad
  \theta(x)=\sum_{p\le x}\log p .
\]
Primes in the interval \((M,N]\) each contribute at most \(\log N\), so their number exceeds \(0.0127N/\log N\). All logarithms here are natural.

For \(1\le j\le900\), the source specifies rational weights \(b_j=jz_j/10000\). The integer vector \((z_j)\) is stored in `Erdos473RatioCoefficients.packed` (9883). Introduce two functions
\[
 L(x)=\sum_j b_j\log\big(\lfloor x/j\rfloor!\big),\qquad
 F(s)=\sum_j b_j\lfloor s/j\rfloor .
\]
The weights satisfy \(\sum_j b_j/j=0\), \(A=\sum_j|b_j|\le412\), and \(g=-\sum_j(b_j/j)\log j\ge0.99\). To see what balance buys, replace each log-factorial by \((x/j)\log(x/j)-x/j\). The contribution proportional to \(x\log x-x\) vanishes, leaving exactly \(gx\). A Stirling bound including the floor error gives
\[
 |L(x)-gx|\le A(2+\log(2x))
\]
for the integer inputs used here. In the difference \(L(N)-L(M)\), the main term is at least \(0.99(N-M)\ge0.99N/34\). The formal estimates are `Erdos473Chebyshev30.logFac_stirling` (9213), `Erdos473Balanced.factorial_estimate` (9468), and `Erdos473RatioCoefficients.balance`, `height_le`, `growth_ge` (9917–9958).

The slope can itself be certified using integers. The stored weights obey \(\sum z_j=0\) and \(\sum |jz_j|=4{,}114{,}844\). The source checks
\[
 27^{10000}\prod_j j^{\max(z_j,0)}
 \ \le\ 10^{10000}\prod_j j^{\max(-z_j,0)}.
\]
Taking logarithms and dividing by 10000 yields \(g\ge\log(2.7)>0.99\). Thus the finite arithmetic underlying the slope estimate consists of one integer product comparison, with signs accounted for before any logarithms are taken. See `Erdos473RatioCoefficients.balance_int`, `height_int`, and `growth_int` (9902–9908).

The second evaluation of \(L\) uses \(\Lambda(p^a)=\log p\) for primes \(p\), \(a\ge1\), with \(\Lambda\) zero elsewhere. The identity \(\log j=\sum_{d\mid j}\Lambda(d)\) gives
\[
 L(N)=\sum_{d\le N}F(\lfloor N/d\rfloor)\Lambda(d).
\]
Thus the coefficient of \(\Lambda(d)\) in the factorial difference is \(F(\lfloor N/d\rfloor)-F(\lfloor M/d\rfloor)\). Subtract the indicator of \(M<d\le N\). What remains is an error term, while the indicator sums to \(\psi(N)-\psi(M)\), where \(\psi(x)=\sum_{d\le x}\Lambda(d)\). A one-sided upper bound on the error now gives the desired lower bound on this difference. See `Erdos473Balanced.factorial_expansion` (9430) and `short_interval` (9521).

## Accounting for the error

For an ordinary prime \(p\), group terms by \(s=\lfloor N/p\rfloor\). This puts \(p\) in \((\lfloor N/(s+1)\rfloor,\lfloor N/s\rfloor]\). There are at most two possible values for \(\lfloor M/p\rfloor\):
\[
 a=\lfloor33s/34\rfloor,\qquad b=\lfloor(33(s+1)-1)/34\rfloor.
\]
Indeed the integer \(\lfloor33N/p\rfloor\) lies between \(33s\) and \(33(s+1)-1\), inclusive. Also \(M<p\) precisely when \(\lfloor M/p\rfloor=0\). Hence the positive part of the error coefficient is at most \(\max(0,F(s)-\min(E(a),E(b)))\), with \(E(i)=F(i)+\mathbf1_{i=0}\). This is `Erdos473OrdinaryCriterion.quotient_envelope` (9570).

For each \(1\le s\le125000\), a Selberg upper-bound sieve controls the prime mass in that interval. In the modulus-one case its counting input is
\[
 \#\{x<p\le y\}\le (y-x)/\log z+z^2,\qquad 1<z\le x.
\]
For a shell of real length \(h=N/(s(s+1))\), the source takes \(z=\sqrt h/\log h\). Twelve explicit upper bounds, selected by the size of \(s(s+1)\), control the resulting expression uniformly for every \(N\ge B\). Multiplying by the maximum prime weight \(\log N\) gives the shell's mass bound. The sieve and its specialization are `Erdos473Selberg.interval_prime_upper` (8496), `interval_prime_envelope` (8607), and `Erdos473OrdinaryShells.explicit_envelopes`, `shell_bound` (10374, 10440).

The positive error coefficients and these twelve constants are rational. Rounding every shell charge upward, in units of \(N/10^{12}\), gives a total integer charge of 12,368,280,909. The proof uses the round upper bound 12,400,000,000, or \(0.0124N\). The cutoff and shell count are fixed even as \(N\) varies. This is why one finite certificate controls an infinite family of intervals. See `Erdos473PackedCredit.certified` (10336) and `Erdos473CreditTransfer.certified_budget` (10557). [Arithmetic replay and all 25 checkpoints](arithmetic-replay-public-receipt.json)

For the tail \(t_0=\lfloor N/125001\rfloor\), balance also gives \(|F(u)-F(v)|\le A\) for all nonnegative integers \(u,v\), by cancelling the linear parts and comparing fractional parts. Since \(t_0\ge10^{14}\), the source proves \(\psi(t_0)\le1.1081t_0\). It also bounds \(\psi(N)-\theta(N)\le2\cdot10^{-9}N\). Prime powers therefore cost at most \(412(2\cdot10^{-9})N\) in the error sum and another \((2\cdot10^{-9})N\) in converting the final psi difference to a theta difference. These bounds are `Erdos473Balanced.floorSum_gap` (9495), `Erdos473Chebyshev30.ordinary_bounds` (9324), `Erdos473OrdinaryCriterion.residual_bound` (9632), and `Erdos473OrdinaryReduction.powers` (9675).

Together the two factorial errors cost at most \(824(2+\log(2N))<10^{-6}N\) in this range. The resulting lower bound, in units of \(N\), exceeds
\[
 \frac{0.99}{34}-0.0124-\frac{412(1.1081)}{125001}
       -413(2\cdot10^{-9})-10^{-6}>0.01306.
\]
This leaves room for the strict \(0.0127\) in the stated result. The final source declarations are `Erdos473OrdinaryReduction.from_envelope` (9689), `count_from_mass` (9723), and `Erdos473PackedCount.mass`, `count` (10578, 10585).

## Extracting primes and descending

Apply the count at \(N=2n\). Write \(H=\log(2n)\) and \(C=10^6\). For \(n\ge B\), `Erdos473TripleConstants.power_budget` (7881) gives \(H\ge45\) and \(10^{12}H^4\le n\). From the top of the counting interval discard \(R=8\lceil CH^3\rceil+8\) integers. This gives the required room for a later move. The full interval has more than \(0.0254n/H\) primes, and the interval ending at \(2n-R\) retains more than \(0.02538n/H\). Its length is at most \(n/17+1\). Divide it into boxes of width \(W=\lfloor1.31CH^3\rfloor\). The prime count exceeds the number of boxes times \(0.56CH^2\), so one box contains more than \(0.56CH^2\) primes. See `Erdos473MatchingBand.retained` (8807) and `prime_bucket` (8842).

A second partition of that box, now at width \(\lceil9H\rceil\), has fewer subboxes than primes. Two primes in one subbox give a pair \(p<q\) with \(q-p\le10H\). A different use of the same dense box gives a triple with \(D\le q-p\le r-q\), where \(D=\lceil0.368CH^2\rceil\). To see this, take the largest prime \(r_0\) in the box and group every prime in the box by its distance below \(r_0\). The innermost group contains all distances less than \(D\), including distance zero for \(r_0\) itself. Then take the rings of distances \([D,2D),[2D,4D),\ldots\). Within a ring \([t,2t)\), any two primes \(p<q\) satisfy \(q-p<t\le r_0-q\). If the triple were absent, every such ring's occupied primes would span less than \(D\).

The interval sieve bounds each occupied set of span less than \(D\) by \(D/\log z+z^2\) primes. With \(z=(16H)^{0.97}\) and \(j=\lceil\log(3.6H)/\log 2\rceil\), the source proves \(W<2^jD\) and
\[
 (j+1)(D/\log z+z^2)<0.558CH^2.
\]
This contradicts the number of primes already in the box. The extracted triple also has \(r-p<W\). These are `Erdos473TripleConstants.scales` (7815), `Erdos473TripleSupply.annuli`, `short_capacity` (8668, 8757), and `Erdos473MatchingBand.supply` (8878).

Finally assume \(k\le CH^3\). If \(k\le0.99CH^3\), expansion uses the pair, adding \(d\le5H\) paths. In the remaining range contraction uses the triple. Its first half-gap satisfies \(d\ge0.184CH^2\), while \(d\le e\) implies \(2d+e\le3(r-p)/4<0.9825CH^3<k\). Either move leaves \(k'\le C(H^3-0.183H^2)\). The left end of the prime interval gives \(16n\le17u+17\), so \(\log(2n')\ge H-0.061\). This absorbs the loss in the logarithmic bound as the number of active labels falls. The right end gives \(u+R\le n\), ensuring \(n'<n\). The same estimates give \(10000k'\le n'\), and parity follows from \(n=u+2t\). See `Erdos473MatchingScale.child_budget` through `child_ratio` (8955–8999) and `Erdos473LargeMatching.big_step` (9031).

Every large step therefore gives a smaller even state with both bounds needed for the next one. At \(n\le B\) the finite cover takes over, and eventually the construction reaches a closing schedule. Starting with \(k=0\) gives the circle at every even order \(2m\ge4\), as recorded in `PrimeCircle.solveBoundary` (10655) and `allEven` (10675).
