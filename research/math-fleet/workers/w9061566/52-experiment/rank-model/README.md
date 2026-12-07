# Cardinality 52 with conditional prefix counts

Let $T\subseteq\{0,\ldots,328\}$ have ordered representation counts $r_s\le7$ and cover every integer from 0 through 328. Write its 52 elements in increasing order as $a_0,\ldots,a_{51}$. The two experiments extend the finite energy relaxation with necessary inequalities. A positive floating-point energy gap leaves the indicated cardinality open. An exact negative gap requires a separately accepted integer dual.

## Seventeen prefix cases

Every representation of an integer less than the next point uses only earlier points. Consequently $a_j$ is at most the first missing sum of the preceding $j$ points. Starting at the empty prefix, append every greater value up to its first missing sum. The recursion rejects an extension exactly when its new diagonal of multiplicity one or one of its new distinct pairs of multiplicity two would exceed seven. These sums are different, since the appended coordinate is strictly largest. A prefix of a genuine cover follows this recursion. The recursion encounters 17 possible five-point prefixes, all ending at or before 9. For each of them, `cap-prefix-branches16.tsv` records the largest first missing sum and the total number of continuations of lengths 5 to 16. The maximum at size 16 is 89 across 407,526,539 continuations. The array of length 1000 in the evaluator suffices because a prefix of size at most 18 has at most 171 unordered pairs, hence its first missing sum is at most 171 and its extension updates entries no higher than 342.

For a branch $P$ and a rank $j$, let $U_{P,j}$ be its certified upper bound for $a_j$. For the first five entries this is its exact branch choice. The next twelve entries are the conditional first missing maxima. Ranks 17 through 25 use the published table of extremal postage bases and the checked fact that every extremizer in each relevant row violates the ordered cap. Ranks 26 through 28 use the independent no-cap suffix enumeration at targets 275, 296 and 320. The paper argument and replay commands for these later ranks are in the adjacent `prefix-cutoff` directory. The unconditional maximum upper bounds over the seventeen branches are printed by `verify-ranks.py`.

Represent the actual branch by $z_P=1$ and all other $z$ by zero. Then $\sum_P z_P=1$. For every $i$, the indicator $x_i$ of $i\in T$ satisfies

$$
\sum_{P:i\in P}z_P\le x_i,\qquad x_i+\sum_{P:i\le\max P,\ i\notin P}z_P\le1.
$$

For a cutoff $e$, define $m_P(e)=\#\{j:U_{P,j}\le e\}$. Then

$$
\sum_P m_P(e)z_P-\sum_{i=0}^e x_i\le0.
$$

The coefficient scale is one. For every independently checked diameter bound $D(t)$, each interval of $D(t)$ consecutive integers contains at most $t-1$ elements. The numerical optimizer adds violated inequalities of this form. `check_spans.py` evaluates the underlying integer certificates. The exact row reconstruction enumerates the actual interval coefficients from its start and $t$.

## Exact patterns on the first 13 sites

The `profile` variant enumerates all $2^{13}$ membership masks on positions 0 through 12. Exactly 722 masks contain 0 and 1, cover the initial interval and have ordered cap seven on their internal sums. Define $y_B$ to be the indicator that the corresponding mask is $T\cap[0,12]$. These masks form a partition. Their five initial points determine the branch. For $a\le12$, $x_a=\sum_{B:a\in B}y_B$. For each $s\le12$ and possible count $r$, the one-hot variable for $r_s=r$ equals $\sum_{B:r_B(s)=r}y_B$, because all summands of $s$ are nonnegative. For $12<s\le24$ the internal representation count is a lower bound for the true count, giving $\sum_{B:r_B(s)\ge r} y_B\le\sum_{v\ge r}p_{s,v}$. Each row has exact integer coefficients in `profile/profiles.py`.

## Reproduction

```sh
python3 verify-ranks.py --replay
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 relax.py 52 --grid 0 --warm --fourth --rounds 14 --output certificate52.json.gz
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 profile/relax.py 52 --grid 0 --warm --fourth --rounds 10 --output profile/certificate52.json.gz
```

The initial 53-point research certificate supplies the warm spectral tables. The current 52-point cardinality is substituted in all bounds. Both extended checkers preserve the original indexing of the 53-point certificate. For a new successful certificate the sign of each inequality multiplier is independently checked against its classification in `exact.py`.
