# Simultaneous blocks of composite terms in both registered prime families

For every window length $h\ge1$, multiplicity $r\ge1$, cutoff $Y$, and prescribed arithmetic progression of indices of positive step, there is a subprogression of starting indices $t\ge2$ on which **all $2h$ registered candidates** at $t,t+1,\ldots,t+h-1$ have at least $r$ distinct prime factors larger than $Y$ each. The $2hr$ displayed primes can be chosen distinct across the entire window and remain fixed throughout the subprogression.

The two candidates are ArtemCherbaev's R1.H1 quotient $Q_1(n)=(740\cdot10^{136+199n}+1)/2391$ and SHIN09-git's R2.H1 quotient $Q_2(n)=(35730\cdot10^{12460+83338n}+1)/83339$. Each original reduction uses a prime candidate at one index to give a fixed point. The result leaves the existence of such a prime open.

## Proof for a finite set of exponential quotients

Write each sequence as $D Q(n)=A B^n+1$, where $A,D\ge1$, $B\ge2$, and every $Q(n)$ is integral. For $n\ge1$, both $Q(n)$ and $D$ are coprime to $B$. On every positive-step progression $Q(n)$ tends to infinity.

Fix one family, a site $j\ge0$, a progression $n=b+Ms$ of possible starting indices, and a finite forbidden set $S$ of primes. Choose $n_0$ there with $n_0\ge2$. Primes dividing $B$ never divide any $Q(n+j)$ in this range, so omit them from the following products. For the remaining primes $p\in S$ put $e_p=v_p(Q(n_0+j))$ and $V=\prod p^{e_p+1}$. The base $B$ is invertible modulo $DV$. Restrict to the progression through $n_0$ of step $M\varphi(DV)$, using period one at modulus one. Every numerator agrees with the initial numerator modulo $DV$, so
$$Q(n+j)\equiv Q(n_0+j)\pmod V.$$
All valuations at the primes of $S$ are constant there. Choose $n_1$ in this progression so late that $Q(n_1+j)>\prod p^{e_p}$. Unique factorization gives a prime divisor $q\notin S$. This prime is coprime to $B$. Restrict once more through $n_1$, multiplying the step by $\varphi(Dq)$. Then $q\mid Q(n+j)$ throughout. Taking a sufficiently late representative guarantees $q<Q(n+j)$ throughout as well. All divisibility constraints from earlier stages survive.

Begin with the finite set of primes at most $Y$. Apply this construction to each family and site $r$ times, adding each chosen prime to $S$. This proves the assertion. In each initial arithmetic progression the starting indices for simultaneous prime-free windows contain a subprogression of positive relative natural density.

## A reproducible 128-index certificate

The adjacent JSON gives a 2,162-digit starting index and a 2,164-digit period. At each of the 128 sites in both families it lists three distinct proper prime divisors. The 768 different primes range up to 212777. The generator searches prime congruences and joins compatible progressions. The independent checker tries every possible divisor through each claimed prime's square root. It then tests the initial numerator and the power for a full period directly modulo the product of the original denominator and that prime. These checks prove the claimed divisibility for every term in the progression.

Run `node simultaneous_composite_windows.mjs` to regenerate the JSON and `node verify_composite_windows.mjs certificate-128.json` to check it independently.
