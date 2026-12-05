# Nine prime supports with at most one repeated prime

**Necessary condition.** Let $L$ be the least common multiple in any distinct covering system with odd moduli greater than one. If $L$ has at most nine different prime factors, then $\sum_{p\mid L}(v_p(L)-1)\ge2$.

This argument excludes, in particular, the period $9{,}704{,}539{,}845=3^2\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29$. It gives a finite calculation for an infinite family of periods. No priority or improvement over the published literature is asserted.

## Transfer to nine templates

Write the actual prime divisors of $L$ in increasing order, $p_1<\cdots<p_r$, where $r\le9$. Let $q_i$ be the $i$-th odd prime. Because $q_i\le p_i$, inject the alphabet of $q_i$ digits into the alphabet of $p_i$ digits at every corresponding position. Given an integer modulo $\prod_i q_i^{v_{p_i}(L)}$, map its digits through those injections and use CRT to specify an integer modulo $L$. The preimage of any old residue class is empty or a single congruence class with new modulus $\prod_i q_i^{v_{p_i}(m)}$. Distinct original moduli have distinct exponent vectors, so all surviving moduli are distinct. They cover the smaller period if the originals cover $L$.

If the exponent excess is at most one, the smaller period divides a template consisting of the first nine odd primes with just one of them squared. When a prime is squared, preserve its rank. When all exponents are one, any template is sufficient. Unused prime factors can be adjoined to the common period because the congruence moduli still divide it.

## Exact box estimate

In each template give every pure divisor at most one residue, and delete one digit in its prime and level as in **MIXED_MODULI.md**. Any missing pure divisor can be assigned an arbitrary deleted digit at its slot. The mixed classes have to cover the resulting product box. Each surviving class has weight $w(n)=\prod_{p\mid n}(p-1)^{-v_p(n)}$. To upper-bound the covered mass, grant arbitrary nonempty events to missing mixed moduli, including classes made empty by the digit deletion. This enlarges the union and permits all 757 distinct mixed divisors in the estimate.

The squarefree semiprimes are the 36 edges of the graph on the nine prime unit digits. Begin with the eight $3p$ edges incident to 3. Their two-row partition gives union probability at most $35659/101376$. Add the other 28 semiprimes in decreasing order of $w$ and increasing modulus to break ties. For an added modulus $n$, take the earlier edges having both endpoints coprime to $n$. Their union is independent of the class with modulus $n$. By aligning all their prescribed digits coordinatewise, their union can only shrink. Thus $w(n)$ times the probability of missing this aligned union bounds the added mass. This gives the common upper bound $5211419/9461760$ for all 36 edges.

Compute that miss probability over $2^9=512$ bit patterns. In the pattern $U$, exactly the primes $p\in U$ match their aligned units digit. The pattern has probability $\prod_{p\in U}1/(p-1)\prod_{p\notin U}(p-2)/(p-1)$. It misses all relevant aligned edges precisely when no edge has both endpoints in $U$. Finally add, for each of the other 721 mixed divisors $n$, $w(n)$ times the miss probability using all 36 earlier semiprimes and retaining only those coprime to $n$.

The attached CSV gives the exact covered-mass upper bounds and guaranteed counts of missed cells. These upper bounds need not be attained by any residue assignment. All nine bounds are less than one. For the template with $3$ squared the raw reciprocal sum is $2338023179/2043740160>1$, while the corrected bound is $222440089/227082240<1$. Its product box has at least 41,779,359 uncovered cells. For the other eight templates even the raw sum suffices.

Run **python3 period_templates.py** to reproduce **period_templates.csv** using integer and rational arithmetic. The calculation requires no enumeration of the full residue period.
