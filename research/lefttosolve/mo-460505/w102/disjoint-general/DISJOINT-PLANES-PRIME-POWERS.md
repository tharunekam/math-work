# Unrestricted prime-power line sizes and the idempotent obstruction

**Theorem.** Every finite balanced Lobachevsky linear space of the registered type has a plane through each exterior point disjoint from the given plane whenever its line cardinality is a prime power (no bound on the cardinality), or whenever its line cardinality is at most 1,000,000. This is an additional necessary condition on a witness, not an existence or nonexistence proof.

Use DISJOINT-PLANES-TO-100000.md, proof commit 195c04e4b54ab33107f95633367ea9467fb151da. We may take k>=7 (the earlier finite result handles 3<=k<=6). If E=0, we have n>=k+1, j>=d-C-1, t=1+(k-1)u<m, coprime u/n=b/a with a|C, n=a z, and

    C=k(k-1), h=(k-1)^2, d=k h, j=d b/a.
    A=d(j-h), B=2A-jC, D=j^2-A,
    D n^2=B n+A, 0<A<B, 0<D.
    B/D < n < B/D+1.

Let c=a-b>=0 and w=(C/a)c. Then j=d-(k-1)w, and 0<=w<=k: the lower bound for j gives (k-1)w<=C+1. Also C divides nw. Put x=nw/C. Dividing A,B,D by h gives

    A'=C(h-w),
    B'=C(2h-k)-(2C-k)w,
    D'=C(k-1-w)+w^2.

Hence dividing D'n^2=B'n+A' by C gives the integral identity

    (k-1-w)n^2+C x^2=(2h-k)n-(2C-k)x+h-w.       (1)

A plane has m(n+1)/k lines and m=(k-1)n+k. Thus k divides n(n+1), and n^2 == -n mod k. Reduce (1) modulo k and use k|nw. We obtain

    (1+w)n == 2n+1-w mod k,
    w == n+1 mod k.

In particular k divides w(w-1). This is an exact idempotent condition independent of any numerical cutoff. As a second useful check, reducing (1) modulo k-1 gives x==n+w mod (k-1).

## Three analytic exclusions

* w=0: B'/D'=2k-3-1/(k-1). The only possible n is 2k-3. At that integer the normalized quadratic is D'n(n-B'/D')-A'= -D'(k-2)^2/(k-1), strictly negative.
* w=k: D'=k and B' is divisible by k. The strict root interval contains no integer.
* w=1: C divides n, so n>=C. Yet D'>=C(k-2) and B'<C(2h-k). The strict root interval gives n<(2h-k)/(k-2)+1=2k<C.

If k is a prime power, the coprimality of w,w-1 implies w==0 or 1 mod k. The interval 0<=w<=k leaves only the three excluded values. This proves the unbounded prime-power claim.

## Finite composite cases through 1,000,000

For any k with distinct prime-power factors q_i, the Chinese remainder theorem identifies all idempotents with choices of 0 or 1 modulo each q_i. Thus only 2^omega(k)-2 nontrivial residues w need be inspected. idempotent_scan.cpp generates them recursively using extended Euclid, then calculates the sole possible integer root n=floor(B'/D')+1 and applies n>=k+1, n==w-1 mod k, C|nw. If any remains it tests the exact equation, using A'%n==0 and D'n=B'+A'/n. It found no case passing even the congruence filter.

Independently, the earlier reduced_scan.cpp does not use the idempotent restriction at all. It enumerates the broader denominator domain and bisects the reduced quadratic in z. Re-executing it through k=1,000,000 found no root. Its 357,124,552 inspected denominator-complement pairs give independent coverage of the entire finite range.

Exact integer arithmetic is used throughout. At the tested cutoff all values fit the specified signed 128-bit types; the CRT products and modular inverse calculations also fit. The reduced source is the exact previously published Git blob, not a rewritten version.

No assumption on plane size, ambient size, representability, translation action or automorphism group enters these arguments. Composite line cardinalities above 1,000,000 with a nontrivial idempotent are not ruled out by the present finite census. All earlier conditional construction searches retain their own scope. No Lean kernel check is claimed.
