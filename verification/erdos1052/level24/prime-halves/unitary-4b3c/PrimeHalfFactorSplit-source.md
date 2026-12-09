# The ordinary factors of a composite prime half

Let $n$ be unitary perfect. Assume that 53 is its unique repeated odd prime and that $v_2(n)\equiv2\pmod4$. Let $s>5$ be an ordinary prime divisor of $n$, with $s\ne53$. Suppose its half $m=(s+1)/2$ is odd, exceeds one, and is composite. The ordinary-component identity gives $m\mid n$.

The native theorem `PrimeHalfFactorSplit.classify` takes just $m\mid n$, oddness, compositeness, $m>1$, and the elementary-primality spelling of `OutsidePrimeBalance.Unique53`. It gives one of three forms.

| Ordinary prime divisors | Certified form |
| --- | --- |
| None | $m=53^e$ with $e\ge2$ |
| Exactly one | $m=53^e q$ with $e\ge1$ and $q$ an odd prime distinct from 53 |
| At least two | $pq\mid m$ for distinct odd primes $p,q\ne53$ |

Removing the whole power of 53 leaves a positive factor prime to 53. If that factor is composite, a prime $p$ in it and a prime $q$ in the complementary factor must differ. Otherwise $p^2\mid n$, contrary to uniqueness. The proof reuses `PrimeHalfNineteen.prime_divisor_nonone` with its modulus equal to the integer to be factored. The earlier `CommonSquarefree.squarefree_divisor` and `distinct_prime_divisors` already give distinct factors in the 53-free case in Mathlib. The mixed formula above retains the full 53-part. The [Lean proof](../../../../../lemmas/PrimeHalfFactorSplit.lean) and [native receipt](factor-split-native-receipt.json) give the full statements and bind the imports.

## Why every such odd half is at least 217

For distinct prime divisors of $n$, `OutsidePrimeBalance.pair_dvd` puts the product of their two components in $2n$. The component at an ordinary $r$ equals $r+1$ by `ordinary_eq`. Thus if an odd prime $r\ne53$ divides both components, then $r^2\mid2n$, and hence $r^2\mid n$, contrary to uniqueness.

- The hypothesis on $v_2(n)$ makes the binary component divisible by 5 by `five_in_binary`. It follows that $5\mid n$. If $5\mid m$, the binary component and the distinct component of $s$ both supply 5.
- The component at 5 equals 6. Since $s\ne5$, $3\mid m$ would force a second supply of 3. The previously proved `UnitaryPrimeHalfNineteen.nineteen_not_dvd` also gives $19\nmid m$.
- Every ordinary prime $r\mid m$ differs from 3 and 5. If $r\equiv2\pmod3$, its component and the distinct component at 5 both supply 3. Thus $r\equiv1\pmod3$.
- If $7,13\mid m$, the distinct ordinary primes $s$ and 13 yield components $s+1=2m$ and 14. They are distinct since $s=2m-1>13$. Hence $49\mid2n$, which implies $49\mid n$. The native lemma `no_seven_thirteen` verifies this calculation from the two-component divisibility and uniqueness.

Under these conditions, `lower_bound_217` gives $217\le m$. If $53\mid m$ and $m<217$, the only positive quotient $m/53$ consistent with exclusion of 2 and 3 is 1, contradicting compositeness. Otherwise the two distinct ordinary prime divisors exceed 5. Among odd primes between 7 and 30 that are 1 modulo 3, only 7 and 13 remain after excluding 19. The pair $(7,13)$ is impossible by the preceding argument, so one prime is at least 31, giving $m\ge7\cdot31$. The candidate $217=7\cdot31$ has prime predecessor 433. This arithmetic observation does not supply a unitary perfect number realizing the bound.
