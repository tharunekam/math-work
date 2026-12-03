# Independent review of small-prime local-governor sharpness

**Result: PASS, with no correction requested.** The note proves its precise
ordinary claim: the number of seventeen-window failures that pass every
shifted-term governor test at every prime below nineteen has order
Theta(X^sigma17). It does not prove a lower count for full governor runs.

## Universal family and exact counting

For n=17^e*q, e>=2 and q a positive seventeen-unit with V17(q)=e, the endpoint
is exactly paid at seventeen. The descending nineteen-term window has only
two seventeen-divisible terms: n has valuation e and n-17 has valuation one.
Its whole cost is therefore e+1. The latter shifted term nevertheless passes
its own local test, since stripping one factor seventeen leaves a number
ending in e-1 digits sixteen and hence producing at least e-1 carries.
The other seventeen-local conditions are immediate from zero denominator
valuation. The displayed q=17^e-1 subfamily is indeed infinite, but the
power-order lower count correctly comes from all suitable words, not from
that sparse example family.

At a fixed ambient cube n<17^d, cost-d padded unit words with at least two
carries correspond bijectively to this family. Length t determines exponent
e=d-t, while the unit condition makes that exponent exact, so different
lengths cannot collide. Conversely the unique valuation of an endpoint
determines its unique padded length. This proves the exact subtraction of
the zero-carry and one-carry word counts. The latter counts are bounded by
8*9^(d-1) and 8*(d-1)*9^(d-2), since every chosen carry pattern has at most
eight first-digit choices and nine choices thereafter. Their O(d*9^d)
total is lower order than lambda^d, lambda=4+sqrt33>9. The global family
definition is independent of the cube, so monotonic interpolation between
adjacent powers of seventeen is valid for arbitrary heights.

For each other small prime and each offset, a failed individual governor
test is an injective translate of the previously bounded single-term
failure set. All six associated exponents are strictly below .803, whereas
sigma17>.803. Removing the finite union of those failures therefore removes
only o(X^sigma17) family endpoints. This argument requires no distribution
or independence assumption. The surviving family provides the lower bound;
the unrestricted seventeen-window upper bound supplies the matching upper.

## Union-bound asymptotics and scope

The additional comparison is sound: B19-F17 is nonnegative and at most the
sum of the other six fixed-prime counts, of order O(X^tau) for tau<sigma17.
As F17 has order Theta(X^sigma17), B19/F17 tends to one. The sum of all local
counts is o(X), so the interval cap in U19 eventually does nothing; U19/F17
also tends to one. These equivalences concern the unrestricted failure set.
They do not supply an equivalent conditioned on full governor runs.

The note preserves the necessary distinction between the 133 small-prime
tests and all-prime governor membership. It also correctly excludes this
family from the actual R4 progression: its endpoints are zero modulo
seventeen, while alignment requires minus one.

## Fixed arithmetic certificate

I independently verified all 133 prime/shift valuation pairs for n=43061
using forward digit carries and direct factor valuations, without importing
author code. The whole seventeen cost is three and its payment is two.
The specifically described 72 two-digit quotient words comprise eight
possible low digits and nine possible high digits; exactly twelve pass
every displayed small-prime test, as reported. This was a fixed word
certificate check, not a search through an endpoint interval. I also
trial-divided 2153 and verified the counterexample to full governor
membership: n-1=20*2153 has valuation one there and central-binomial
valuation zero. No previous large-height audit was repeated.

Reviewed note SHA256: `b7185c3032a59accf871abf0d6932904da092b816fd425e13260d1bce0ef3892`.
Example SHA256: `9f760a747fbe7726d62ba89804abb6a19e7bfb7e25a512b4ac007ee6438c65dd`.
The JSON review binds the frozen joint-count theorem, exponent certificates,
and exact finite-count addendum. No Lean, original-result, catalog-closure,
or successful aligned-endpoint claim is made.
