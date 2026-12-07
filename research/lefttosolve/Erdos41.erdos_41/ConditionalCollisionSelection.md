# Deterministic extraction with simultaneous prefix quotas

The elementary finite proof in [LinearCollisionDensity.md](LinearCollisionDensity.md) can return a witness in polynomial time in the length and bit size of a finite input row. The arithmetic uses rational numbers throughout. The method also accepts any explicit family of distinct forbidden supports of sizes two through six.

At a checkpoint $n$ specify a minimum $l$ for the selected population and a maximum $u$ for the number of fully selected original supports. As before, treat every site with degree greater than the chosen threshold as high. At most $b$ supports have fewer than two low sites; here $b$ is their exact count. Let $X$ count selected sites and $Y$ count all surviving low projections of the other edges. Projections retain their multiplicities. The whole-edge count is at most $Y+b$. Use independent Bernoulli choices with rational parameter $p$. The exact means are $\mu_X=pn$ and $\mu_Y=\sum_f p^{|f_{\rm low}|}$.

Take two terms for each checkpoint in the following nonnegative score:
$$
 \Phi=\sum_n
 \left(\frac{X-\mu_X}{\mu_X-(l-1)}\right)^2+
 \left(\frac{Y-\mu_Y}{u+1-b-\mu_Y}\right)^2.
$$
Both failure gaps in the denominators must be strictly positive. If any quota fails, the appropriate term is at least one because the counts are integers. Deleting the maximum of every triggered edge then keeps at least $l-u$ ranks at every successful checkpoint.

The unconditional expected score is the sum of the exact variances divided by their squared gaps. Each count is a sum of indicators $I_S$ for selected sets of at most six sites. Products obey $I_S I_T=I_{S\cup T}$. Expand and combine equal unions. Conditional on any previously fixed flags, the expectation of $I_U$ is zero if a site is rejected and otherwise is $p^j$ for the number $j$ of undecided sites in $U$. Thus assigning the next bit requires two evaluations of a rational polynomial of degree at most twelve. Keep the smaller conditional expectation and repeat. The algorithm checks the exact weighted average identity at each site. If the initial score is less than one, the final score is less than one and **every** requested quota is met. Even without that initial certificate, a final score below one certifies the particular selection.

This derandomizes the finite grid proof. At each tested cutoff choose $l=\lceil 7pn/8\rceil$ and $u=\lfloor3pn/8\rfloor$ with $p=1/(8C_0)$. Its bounds give $b\le pn/8$ and $\mu_Y\le pn/8$. Both integer failure gaps exceed or equal $pn/8$. Therefore the sum of the variance terms is bounded by the very same sum of Chebyshev estimates proved less than one there. Its count of $pn/2$ retained sites and the interpolated quota follow for the actual output.

For $K$ checkpoints and $m$ input edges, a direct expansion uses at most $O(K(n+m)^2)$ pairs of indicators. There are two evaluations per rank. The union masks use $n$ bits. Each rational denominator from a mean uses at most the sixth power of the sampling denominator, and the common score denominator has polynomial bit length in the input. For an integer row the primitive supports themselves can be obtained in polynomial time by listing the sorted triples, grouping by sum, cancelling equal entries and deduplicating supports. These bounds establish polynomial complexity for finite instances; practical costs depend on the numbers of sites and edges.

Run `node derandomize_collision_prefixes.js` with a JSON instance on standard input. Ranks in the input edges start at zero and a checkpoint `end` counts the ranks from zero through `end-1`. The input takes `n`, the Bernoulli `numerator` and `denominator`, the `edges`, and an array of `checkpoints` giving `end`, `degreeLimit`, `minSelected` and `maxTriggered`. The output includes reduced rational scores, the retained ranks, and the actual count at each checkpoint. Both the theoretical and the measured prefixes can be read directly from that output.

## Independent checks

The test in `verify_conditional_collision_selection.js` computes the unconditional variance score by exhaustive weighted enumeration of 128, 512 and 4,096 selections, independently of the polynomial calculation. One case has repeated projections. It also checks an actual integer family with unbounded vertex degrees:
$$
 0,\ 1,\ 16,\ 3\cdot16-1,\ 16^2,\ 3\cdot16^2-1,\ \ldots .
$$
The only primitive supports consist of the two anchors and one matched pair $x,3x-1$, giving $3x=(3x-1)+1+0$. In any primitive relation the coefficient at each base-16 position has absolute value at most twelve, and the constant digit has absolute value at most six. Successive reduction modulo 16 forces each digit to vanish. A nonzero pair then consumes three copies on one side and one on the other, leaving exactly the two anchors. The native check independently enumerates and cancels all sorted equal-sum triples on the first eighteen sites.

On the 98-site family the exact initial score is $28628681/42928704$ and the final score is $1/324$. The selected independent set retains 13, 25 and 50 sites at checkpoints 26, 50 and 98. Another instance with eight disjoint triples selects 18 sites, triggers three edges and retains 15. Both executions and all three brute-force expectation comparisons are recorded in [the native receipt](receipts/conditional-collision-selection-native.json).

The finite algorithm implements the given checkpoint estimates. It does not establish their linear collision hypotheses for all bounded-cubic integer sequences. That is still the Erdős 41 obstruction.
