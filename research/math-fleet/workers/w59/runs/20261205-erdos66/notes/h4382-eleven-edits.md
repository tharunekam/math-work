# Extending the 346-point witness requires at least eleven changes

Let $F$ be the archived [H4382 witness](../search/intermediate/horizon-4382.json). It meets the registered dyadic bounds on every row from 64 through 4381. For every $A\subseteq\mathbf N_0$ meeting those bounds on rows 64 through **4382**,
$$
 |(F\setminus A)\cap[0,4382)|\ge7,\qquad
 |(A\setminus F)\cap[0,4382)|\ge4.
$$
The insertion bound and the exclusion of at most five deletions are in [the preceding calculation](h4382-ten-edits.md). This calculation excludes exactly six deletions with an unrestricted number of insertions. The minimum distance above the resulting lower bound of eleven remains undetermined.

## Counting the deletion sets

The seam has 40 ordered representations from 20 disjoint off-diagonal pairs, against a ceiling of 32. At least four distinct pairs must lose an endpoint. Choose those four and one endpoint of each in $\binom{20}{4}2^4=77{,}520$ ways, then choose any two of the remaining 342 donor points. This covers every relevant six-deletion set in 4,520,268,720 presentations. There are 3,820,565,448 distinct such sets. Indeed, for exactly $j$ broken seam pairs, $j=4,5,6$, the number is the coefficient of $t^6$ in
$$
 \binom{20}{j}(2t+t^2)^j(1+t)^{306}.
$$
The respective counts are 3,665,029,320, 153,055,488 and 2,480,640.

## A necessary test on ceilings and floors

For a proposed insertion $x\notin F$ and each earlier row $n$ where $F\cup\{x\}$ exceeds its ceiling, record a clause. Its members are the original donor points participating in at least one ordered representation of $n$ in $F\cup\{x\}$. At least one of these points must be deleted if $x$ is inserted. Deletions can only decrease a count, and additional insertions can only increase it. These clauses impose necessary conditions even when a single deletion is insufficient to cure an excess.

Fix four selected seam endpoints $D_0$. Temporarily admit all original surviving points and every insertion whose clauses could be hit by $D_0$ and two arbitrary donor points. To test the latter condition, pick an uncovered clause. Any two-point cover uses a point in that clause. For each possible first point, check whether any second point covers all remaining clauses. A donor whose set of hits is contained in another set of hits can be ignored in this preliminary test. If the resulting maximal tentative set misses a floor already deficient in $F\setminus D_0$, reject the core.

For each remaining core, choose a deficient row with the fewest candidate new unordered pairs. Every completion must use at least one such pair. Enumerate possible last two deletions consistent with the clauses of the pair's operands, and pool the results across pairs. When one operand has an unhit clause, one of the two deleted points must hit its first unhit clause. This enumerates 9,354,894 concrete extra-deletion pairs among the 14,609 cores that reached this stage. For any six fixed deletions, require every newly used operand to satisfy *all* of its ceiling clauses with those six deletions.

After two further deletions, any newly deficient row must have lost a pair involving one of the two points and must have been less than four above its floor. Evaluate these rows and every originally deficient row using the maximal tentative set. This leaves 2,382 six-point presentations, representing **2,036 distinct sets**. All screening uses rows below 4382. Allowing extra points or ignoring additional ceilings at this stage can only enlarge the surviving list.

## Exact completion on the surviving sets

Start with the exact remaining donor $B=F\setminus D$. Screen every possible insertion individually against *all* ceilings through 4382. A completion can use only individually admissible insertions. If their union with $B$ still misses a floor, reject. This rejects 506 deletion sets. For the remaining 1,530, choose an unmet floor and an undecided insertion that could contribute on it. Explore exclusion and inclusion of that point. Reject a state if its maximal possible set misses a floor or if its current set exceeds a ceiling. A current set meeting every bound is itself a witness. There were **291,738 Boolean search states and zero completions**. All [767 earlier maximal survivors](../receipts/six-maximal-survivors.tsv) from the restricted seed calculation appear among the 1,530.

The coordinate 4382 is free in the distance. Removing six original points destroys at most twelve of the 40 seam representations, leaving at least 28, already above the floor of 16. Any putative completion can drop the point 4382; earlier rows are unaffected. Points above 4382 never affect these rows.

## Replay

From the worker run directory, create the small whitespace-delimited donor input from the archived JSON. The first two integers are the horizon and cardinality, followed by the coordinates.

~~~sh
python3 -c 'import json; w=json.load(open("search/intermediate/horizon-4382.json")); print(w["horizon"],len(w["elements"]),*w["elements"])' > donor.txt
c++ -O3 -std=c++20 -Wall -Wextra -Werror -pedantic search/screen_six_deletions.cc -o screen-six
c++ -O3 -std=c++20 -Wall -Wextra -Werror -pedantic search/verify_seed_extensions.cc -o verify-six
./screen-six < donor.txt > six-patterns.tsv
./verify-six six-patterns.tsv maximal-survivors.tsv witnesses.tsv --patterns < donor.txt
~~~

The [receipt](../receipts/horizon-4382-eleven-edits.json) gives the exact inputs, source hashes, commands and output. The terminal verifier also independently enumerates every ordered pair for any purported positive result. These computations concern the fixed finite witness and band; the registered infinite Erdős 66 problem remains open.
