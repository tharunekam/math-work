# Independent review of exact fixed-prime window counts

**Result: PASS.** The universal counting identity, the bounded carry automaton,
and the distinction between exact local counts and the final union bound are
correct. This is an ordinary mathematical and source review, with no Lean or
endpoint-existence claim.

## Carry identity and histogram

For each digit boundary a>=1, the carry is
`floor((2*q+b)/p^a)-2*floor(q/p^a)`. This is zero or one. Increasing the initial
carry b from zero to one adds one exactly when p^a divides 2*q+1, proving
`K_{p,b}(q)=V_p(q)+b*v_p(2*q+1)` after summing. The statement includes q=0 and
binary p; padding with high zero digits adds no outgoing carry.

The implementation's direction of traversal is sound. It scans most-significant
digits first to enforce the upper bound with a prefix-tightness state. It guesses
the top outgoing carry and propagates carry relations backwards; after the lowest
digit it requires the prescribed initial carry. For any fixed digit string and
initial carry there is exactly one forward carry chain, so exactly one guessed
chain survives. Summing the outgoing states counts precisely K. The unit flag
excludes a zero lowest digit, and hence excludes zero as required. The threshold
shortcuts cover nonpositive thresholds and the maximum possible digit count.

## Exact residue partition and absence of overlap

Let P=p^e0>=L. When n mod P=r>=L, each window remainder r-i lies strictly between
zero and P. Its valuation is unchanged by adding P*q, so the whole cost is fixed
as `v_p(r!)-v_p((r-L)!)`. The boundary identity then gives exactly formula (3).
Quotient zero is allowed because r>=L already ensures the lower endpoint.

When n mod P=j<L, n-j is the unique window term divisible by P. Writing
n-j=p^e*q with p not dividing q determines e and q uniquely. Every other offset
differs from j by an absolute amount less than P, so its valuation is exactly
that of the difference. The whole cost is therefore
`e+v_p(j!)+v_p((L-1-j)!)`. This proves formula (5). The unit condition both
enforces exact e and excludes q=0; the resulting endpoint is at least P>=L.
The bounds p^e<=X and q<=floor((X-j)/p^e) include every allowed endpoint and
exclude none. The incoming carry `floor(2*j/p^e)` remains in the calculation,
including carry one near the cutoff. The two residue classes are disjoint and
exhaustive, and distinct high pairs (e,j) cannot represent the same endpoint.

These arguments also cover L=1, P=L with an empty low sum, empty quotient ranges,
nonpositive carry thresholds, and both extreme window offsets.

## Numerical provenance and scope

I checked the frozen script and companion hashes, all 28 stored fixed-prime
records against the independent root audit, the four sums and interval caps,
the printed ratios, and the audit case counts implied by the source loops.
Each new union budget is at most its frozen companion cube budget. I did not
repeat the broad endpoint scans or claim an additional numerical validation.

Each fixed-prime count is exact. Summing over different primes is only a union
bound, because their failure sets can overlap. Governor inheritance already pays
primes p>=L, so the remaining sum correctly uses p<L. Subtracting this upper
budget from a governor-run lower count would force successful windows, but this
note supplies no such lower count. The prior asymptotic exponent remains valid;
no conditional failure density or new endpoint is inferred.

The reviewed note SHA256 is `2596a9d7673e7e7f0015ead81dd80e8f06e732ca80b7c34ff6ed83e64475ba3c`; source script SHA256 is `f0e31f9daf16a426a8634c58fce051e327275106775e06b56b5b49329298ec1f`;
integer output SHA256 is `07a75f4f246a421803f0e23d78f48cdc12260934d73af06bee4a9dbf584a4d87`. The exact-hash JSON report contains the
four integer certificates and all source bindings. No correction is requested.
