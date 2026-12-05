# Sharp order of growth for distances permitting a shared prime

For the admissible shift set S, let D be its set of positive differences. Then

    |D ∩ [1,H]| = Θ((log H)^4).

The upper bound is in SPARSE-DISTANCES.md. The lower bound has an explicit family and uses only elementary Fibonacci inequalities.

Fix N≥2 and choose a,b,c,d independently from 0 through N−1. Put

    s=24N+3a+1,   v=15N+3b+1,   t=4N+c,   u=N+d.

Both F_s and F_v are odd because their indices are 1 modulo 3. Hence the two shifts F_s+F_t² and F_v+F_u² are admissible, regardless of the parities of t and u. Write

    z=F_s−F_v+F_t²−F_u².

The Fibonacci recurrence gives F_(j+2)≥2F_j for all j. The doubling identity gives F_j²≤F_(2j−1) for j≥1. Therefore F_v≤F_(18N), F_t²≤F_(10N), and F_u²<F_(4N).

The first differing coordinate of (a,b,c,d) determines the sign of the difference between two values of z, with the sign reversed at a subtractive coordinate.

* A change in a shifts s by at least three. For s'<s one has F_s−F_(s')≥F_(s'). The minimum magnitude is therefore at least F_(24N)>3F_(18N), exceeding the combined changes in the other three terms.
* A change in b with a fixed has magnitude at least F_(15N)>2F_(10N), exceeding the combined changes in the two square terms.
* When a,b are fixed, a unit increase at square index t increases F_t² by at least F_t. Indeed (F_t+F_(t−1))²−F_t²≥F_t for t≥2. Thus a change in c contributes at least F_(4N), exceeding any change in F_u².
* With the other coordinates fixed, F_u² is strictly increasing for u≥2.

It follows that the N^4 choices all give distinct distances. Every distance is positive because F_s dominates the two subtracted terms. Each is at most F_(27N+1) because s≤27N−2 and F_t²≤F_(10N). The elementary upper bound F_j≤2^j implies

    |D ∩ [1,2^(27N+1)]| ≥ N^4.

For sufficiently large H take the largest N with 2^(27N+1)≤H to obtain the lower asymptotic bound on every prefix. The description in terms of shared primes follows by adding the same prime 3 to each of the two shifts.
