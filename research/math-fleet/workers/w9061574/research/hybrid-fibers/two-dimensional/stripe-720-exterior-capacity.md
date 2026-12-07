# The exterior prime coordinates cannot complete a missing ordinary class

The 148,593 exterior primes occupy exactly **53,601 independent prime coordinates**. At every coordinate $q$ there are strictly fewer than $q$ assigned primes, even before checking their low support. The closest coordinate has 37 primes at $q=41$. This is also the largest ratio $N_q/q$. Thus the exterior roster can never turn an incomplete ordinary covering into a complete one on the low exponent torus, for **any rephasing of the ordinary or exterior rows**. For any particular ordinary phasing, its survivor classes are decisive. For the actual stage-16 ordinary phasing, the explicit $(9,1)$ class survives.

## General finite CRT theorem

Let $L>0$ contain every ordinary row period and every low period, and include $4$ in $L$. Let $Q$ be a finite set of pairwise-distinct primes coprime to $L$. On a residue class $z_0$ modulo $L$, allow $N_q$ exterior conditions at each $q\in Q$. Even if each condition may select its own **arbitrary set of at most $q$ points** in $(\mathbb Z/q)^2$, this family cannot protect the whole low class when $N_q<q$ for every $q$. The statement holds with arbitrary low supports, line directions and intercepts. One may also forbid one additional chosen point in each coordinate.

Indeed, at most $N_q q+1\le(q-1)q+1<q^2$ points are forbidden at $q$. Choose a surviving pair at each $q$, separately for every fixed $z_0$. The two-coordinate CRT yields positive exponent pairs attaining $z_0$ and every selected high pair, with infinitely many translates. For the odd-power alternative of degree $D\ge1$, choose the distinguished point to be the origin. For any odd prime divisor of $D$ outside $L$ and $Q$, append an independent nonzero residue pair. For primes dividing $L$, grid membership is already determined on the low class. The quartic exception is determined there because $4\mid L$.

Consequently, a global full cover with these exterior rows exists for a given ordinary phasing and degree only if all low classes are **already covered by ordinary rows or the algebraic conditions detected on the low moduli**. The converse is immediate. In particular the exterior family is irrelevant to *full* coverage even when its high-density contribution in the exponent plane is substantial. This conclusion leaves open the possibility of a fully covering different ordinary phasing. Reassigning only exterior primes cannot repair a missing ordinary class. To obtain a contribution to full coverage from a coordinate $q$, a necessary resource is at least $q$ primes assigned to that same coordinate. For $q=41$ the current deficit is four. Reaching this count is only a necessary condition.

## Application to the actual progression

Every ordinary character period has only the recorded 13 ordinary prime factors. An exterior prime $p$ has a high factor $q$ coprime to its low period $h$. The pair of generators has nontrivial high image of order $q$, so a given prime can contribute at most one affine line of $q$ points on a low residue class. The checker verifies $2^{hq}=3^{hq}=1$ modulo $p$ and that $2^h,3^h$ are not both 1, as well as primality and distinctness of the assigned external $p$. The preceding obstruction verifier checks that every ordinary row misses $(9,1)$ modulo its own period. Its second exponent is 1 modulo $L$; this excludes all the low odd-power grids and the quartic exception. Therefore the actual ordinary progression cannot give a full cover even after **arbitrary changes of all exterior phases and arbitrary choice of degree** within this finite family.

## Reproduction

```sh
node stripe_720_exterior_capacity.mjs
```

The complete cheap replay uses the established exterior generators. The source has SHA256 `7ff3e4ace6a072272c284707453eff3fbf5d653f4b9d60dd6ee92d61259b61d9`. The sorted two-integer $(q,N_q)$ rows have SHA256 `490e5f9757f1685b0fa05120e9a07adedda1f68256d2fa55293969f05f039f80`. The Lean companion states the arbitrary-set local capacity theorem and the independent two-coordinate CRT realization. The exact roster enumeration is the finite executable input.
