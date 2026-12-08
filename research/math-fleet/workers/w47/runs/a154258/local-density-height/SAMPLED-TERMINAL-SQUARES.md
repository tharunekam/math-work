# Sampling arbitrary near-maximal squared Fibonacci indices

Let a modulo a fixed even integer M be locally admissible for Sun's A154258. Put alpha=(1+sqrt(5))/2, take one supporting pair (s0,t0), and set P=lcm(4, the Fibonacci state period modulo M). Fix 0<epsilon<1/4. For each sufficiently large X let J=log_alpha X and let b_X be the last integer congruent to t0 modulo P with F_(b_X)^2 ≤ X/8. Then b_X=J/2+O_M(1). Independently at every X, choose **any nonempty subset** T_X of the indices t congruent to t0 modulo P in
\[
 b_X-\epsilon J/16\ \le t\le b_X .
\]
The subset can contain a single index, a sparse nonperiodic sample, or the whole window. It is fixed for that X before counting inputs. There are constants c,d>0 depending on the fixed progression and epsilon, uniform over all these samples and X, such that at least dX integers n in [X,2X] in the specified class have a matching of at least c |T_X| original representations. All matched squared indices belong to the prescribed sample. The matched ordinary indices, squared indices and prime summands are each pairwise distinct. Every matched ordinary index satisfies
\[
 (1-\epsilon)\log_\alpha n\le s\le (1-\epsilon/4)\log_\alpha X .
\]
The prime summands are at least X. One can also impose on these same inputs the condition that every eligible representation of n has max(s,t)>c' sqrt(log n), for a further constant c'>0.

In particular a sample in a terminal window of width w(X) tending to infinity arbitrarily slowly supplies order w(X) matched distinct primes on a positive proportion of each dyadic interval by taking every compatible index in that window. Every squared index then equals (1/2)log_alpha n+O_M(1+w(X)). With T_X={b_X} the single chosen square is comparable to X, uniformly over X at fixed M. These estimates draw from actual primes in a fixed reduced residue class.

## Uniform second moment at each selected square

Restrict ordinary indices to s=s0 modulo P in the band
\[
 (1-\epsilon/2)J\le s\le(1-\epsilon/4)J .
\]
There are at least a constant times log X such s. The same proof allows any subcollection of this band of size at least a prescribed positive multiple of log X, with the constants allowed to depend on that multiple. All shifts F_s+F_t² are positive and at most X/4 for large X. All yield the same reduced odd prime class a−F_(s0)−F_(t0)² modulo M. Count primes in [X,3X/2] in that class. Their number is at least a positive constant times X/log X by the fixed-progression prime number theorem. For each sampled t, summing over ordinary indices gives at least c1 X representations with input in [X,2X]. At fixed t the sum over these inputs of the squared multiplicity is at most c2 X, uniformly in t: translate by F_t² and apply the one-coordinate second-moment estimate for p+F_s on a single class modulo four in local-density-height/RESEARCH.md, commit 9205de244b37db9abb0bf2bee0e5033e26876910. Its elementary inputs are the usual uniform upper-bound sieve for prime pairs and the Fibonacci/Lucas difference factorization. Cauchy–Schwarz now gives at least c3 X occupied inputs for each t.

Let k=|T_X|. Counting occupied pairs (n,t) gives at least c3 X k. Each n contributes at most k of them and the interval has at most 2X integers for large X. Thus at least c4 X inputs have v_n≥c4 k occupied sampled squared indices; reducing the constant once suffices for both conclusions.

## Shared ordinary indices for a completely arbitrary sample

Let W(h)=product over primes dividing h of (1+1/p) for positive h. A square-weight form of the rank argument gives an absolute bound
\[
 \sum_{j\le A} W(F_j)^2\ll A .
\]
Indeed expand the product over squarefree d with coefficient lambda(d)=product_(p|d)(2/p+1/p²). If the Fibonacci rank z(d)≤Y, every prime factor has its rank ≤Y. The product of primes of rank ≤Y divides the product of the first floor(Y) positive Fibonacci numbers and has logarithm O(Y²). Mertens' product bound through Y³ and the logarithmic bound on the remaining factors give product_(z(p)≤Y)(1+1/p)≪log(2Y). Therefore the sum of lambda(d) with z(d)≤Y is O(log²(2Y)). Dyadic summation gives convergence of sum_d lambda(d)/z(d). Counting rank multiples proves the displayed estimate.

For every fixed t in the sample the other selected t' have the same parity, and
\[
 |F_{t'}^2-F_t^2|=F_{|t'-t|}F_{t'+t}.
\]
Each difference index |t'-t| occurs at most twice and each sum index t'+t at most once. Both ranges are bounded by a constant times J. Cauchy–Schwarz and the square-weight estimate show **for each t individually**, even in an adversarial sparse sample,
\[
 \sum_{t'\in T_X,\ t'\ne t} W(|F_{t'}^2-F_t^2|)\ll J .
\]
For fixed s,t,t', a pair of prime witnesses at the same n has this nonzero difference, of absolute value at most X. The upper-bound sieve gives O(X W(h)/log² X) such inputs (opposite-parity prime differences contribute none except the excluded prime 2). Summing over O(J) eligible ordinary indices and these k row sums shows that the total number of ordered pairs of witnesses sharing an ordinary index and using different t is at most C X k. Compared with controlling the rectangular diameter, the rowwise estimate stays uniform over the locations of the selected indices.

Remove the inputs for which this collision count exceeds (2C/c4)k. Among the earlier occupied inputs there remain at least (c4/2)X. At each such n choose one witness for each of its v_n occupied squared indices. If the chosen ordinary indices have multiplicities d_s, their total is v_n and sum_s d_s²≤v_n+(2C/c4)k. Cauchy–Schwarz gives at least v_n²/(v_n+(2C/c4)k) distinct ordinary indices, hence at least a constant times k. Choose one of the retained pairs per ordinary index. The squared indices stay distinct.

The squared summands for distinct selected t differ by at least a constant depending on M times X^(1−epsilon/8), because t≥b_X−epsilon J/16 and consecutive large squared Fibonacci numbers grow by a fixed factor. Every chosen ordinary summand is O(X^(1−epsilon/4)). Thus the shift intervals for distinct t are disjoint for all sufficiently large X, which proves the required distinctness of the prime summands. The stated lower bound on s relative to n follows from n≤2X and the stricter lower bound on s relative to X.

Finally, among all n in this interval, inputs admitting any eligible representation with max(s,t)≤c' sqrt(log(2X)) are at most O((c')² X)+o(X). There are at most (c')² log(2X) index pairs, and at most O(X/log X) choices of the prime for each. Choose c' small compared with the previous positive proportion and discard these inputs. This proves the simultaneous height conclusion.

The general finite extraction is in SampledWitnessMatching.lean. The 186-row eight-spoke counting certificate is a separate module. The finite-period theorem and its unbounded extensions establish the local hypothesis in every residue class for the moduli described in ALL-CHARACTERISTIC-TOWERS.md. This result differs in scope from the earlier initial rectangles with independently growing index bounds (a58ca8a40b5071fa5698fa267e8972da8c1e1e9a) and the earlier lower-index obstructions (2ef8df454674038010fe207bed7f1e1fa90af074). It permits arbitrary selections of squared indices at the moving upper end of the possible range. Individual n outside the positive-proportion conclusion remain unresolved.
