# Nonparallel reflection paths: exact denominator budget

Research only. No balanced asymptotic proof.

## Integer rotation chains

Let T be a nonintegral rational rotation of the plane, with matrix
(a,-b;b,a)/q, q>1, gcd(a,b,q)=1, a²+b²=q².
Then gcd(a,q)=gcd(b,q)=1 (any prime dividing q and one numerator divides the other). Also q is odd: an even q forces both a,b even by reduction modulo 4. In particular gcd(2a,q)=1.

For a finite consecutive rotation chain z_j=T^j z_0 in Z², 0≤j≤m, each coordinate f satisfies

    2a f_j = q(f_(j−1)+f_(j+1)), 1≤j<m.

By induction on k, q^k divides both coordinates of z_j whenever k≤j≤m−k. The base case is trivial. For the step, the two neighbors are divisible by q^(k−1); their recurrence forces q^k | 2a f_j, and Bezout cancellation gives q^k | f_j. This proof does not require Gaussian unique factorization.

There is a sharper uniform necessary condition:

    q^m divides |z_0|².

For even m=2k, the middle vector is divisible by q^k. For odd m=2k+1, both middle vectors are divisible by q^k. Divide them by that power; the resulting integer vectors (x,y),(u,v) still satisfy qu=ax−by, qv=bx+ay. Multiplying by x,y and adding gives a(x²+y²)=q(ux+vy); coprimality yields q | x²+y². Norm is invariant under rotation, giving the claimed q^m divisibility. If z_0≠0 and its squared norm is at most X, then m≤floor(log_q X).

The divisibility exponent is sharp: for primitive opposite-parity positive integers r,s, let v=r+is, q=|v|² and T=v/bar(v). The consecutive vectors v^j bar(v)^(m−j) are integral and have squared norm exactly q^m. The rational matrix is primitive because r,s are coprime and have opposite parity.

## Consequence for two intersecting reflection axes

Let B be a finite set of integer points, C a common rational intersection point of two axes with rational reflection matrices. Exclude C from B. Let H>0 be an integer with HC integral, and X=max_(z in B) |H(z−C)|². Let the composition of the two reflections be a primitive rational rotation of denominator q>1. For each reflection make an edge between two distinct points of B that it exchanges. Each color is a matching. There is no repeated edge of the two colors: that would give a nonzero fixed vector of the composite rotation. The union is a disjoint union of paths. Indeed a cycle would give a nonzero periodic integer rotation chain of unbounded length, contradicting q^m | its squared norm. On every path with V vertices the subsequence of alternate vertices follows T or T^(-1) for floor((V−1)/2) consecutive steps; the integer rotation argument applies to the vectors H(z−C). The inverse rotation has the same denominator. Thus

    V ≤ 2 floor(log_q X)+2,
    m_1 + m_2 ≤ |B| − ceil(|B|/(2 floor(log_q X)+2)),

where m_i is the number of distinct exchanged pairs for axis i. If B is in a scalar affine lattice with C in the same lattice, use the smaller quotient coordinates instead of H(z−C). If q=1 the proof does not apply (finite rotation cycles can occur). If C∈B, remove that isolated vertex and count it separately.

For a pin on a given axis each exchanged pair is an actual equal-distance pair. This bound counts the particular reflection-induced repetitions, not all coincidences, nor a lower bound for the unrestricted distance palette. In fact the exact experiment below has maximum pinned fiber two; it does not achieve an asymptotic gain.

## Complete mixed-distance construction and review

Use generation 99 translated-phases.json pinned at a2ee1497ebb76797067e328f3e680a5f24db71e7, n=256, eight fixed split primes, P=1417, L=1921, g=−19+12i, M=2PL. Keep all type quotas, parity and actual full/erased prime statuses. Replace type zero of each color by nonparallel pin-axis orbits and alternating reflected target chains, preserving the same squared radius cap. Enumerate axes, five center translates and lengths 3,5,7, then pack chains and quota-fill. Each candidate is evaluated with its entire mixed palette, not an envelope.

11,520 proposed chains, 2,606 eligible (1,144 length three, 822 length five, 640 length seven); counts include repeat patterns and orbit overlaps. Best at center zero, directions g and g(2+5i), denominator 29, complete K=14525 vs 14830; type-zero pair K=588 vs 733. Actual 8 and 24 pins on the two representative axes, 11 distinct interior shared targets, 6 and 7 distinct selected reflection pairs and 448 witness edges counted with repetition across pins. Baseline and best both have max pinned fiber two, min pin 226. Total pinned deficits change from (3608,1240) to (4604,972). No bilateral high-multiplicity improvement. Previous best affine-grid mask K=13884 remains better. All 256+256 points distinct; primitive spectra, actual two-block assigned-prime coverage and 4R²<Q; actual maximum squared radius unchanged.

Separate BigInt replay from pushed bytes checks 131072 full mixed pairs, 262144 block divisibilities, 8192 local status checks, all listed witnesses, and 17280 synthetic rotation chains with 138240 coordinate divisibility checks. The replay initially serialized a bad nested-map maximum as null; first attempted correction exceeded JS spread size. Iterative maximum fixed it, replay now confirms 2. Separate arithmetic implementation and ordinary proof review, not external human review. The recurrence/Bezout arguments above were checked algebraically, including odd-length norm divisibility and degenerate q=1 exception. Sharp examples are verified by the separate script norm-chain-sharp.js. All finite parameters chosen by worker, no global optimization claim, no growing weighted prime mass.

Local Lean/lake unavailable and direct GitHub DNS fails. The now-completed 501-declaration research checker is archived separately. New declarations are candidate research extensions, not a completed root, official acceptance or upstream proof. Preserve fixed-proportion epsilon/H.
