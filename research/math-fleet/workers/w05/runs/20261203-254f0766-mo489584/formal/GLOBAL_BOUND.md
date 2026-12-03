# Quantitative global length bound from a shortening witness

The standalone source is `GlobalLengthBound.lean`; its verification status and
exact source hash are in `global-length-bound.receipt.json`. The previously
checked `MaximumPrincipleMinimal.lean` is preserved byte-for-byte as the prefix
of the new file and remains unchanged in its own location.

## Verification

The entire new standalone file passed the pinned Lean 4.33.1 kernel check with
exit code **0** on its first actual compiler invocation. The two new theorem
axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
The initial invocation was blocked by the common runtime lock before Lean
started; the successful queued invocation acquired the lock at
2026-12-03 08:32:00 UTC and reported 4.6 seconds for imports.

Verified source SHA256:

`31389ff813c95dbf69ac15602cb8f6f1666af449f399dc2b4b0cd9242b977712`

The earlier verified base remains unchanged at SHA256:

`ed15b98062bef682f98ed89620af32be8c4991e80f2f112c0375ab2bca325c21`

Exact receipt: `global-length-bound.receipt.json`.
Successful full output: `global-length-bound.queued.log`.
Reproduction wrapper: `check-global-length-bound-queued.sh`.
Compiler and dependency pins: `../../lean-runtime/manual-lean-path.json`.

This checks an auxiliary theorem under explicit hypotheses. It is not an
official `tools/check.sh` acceptance, a submission, or a proof of the full
MO 489584 statement.

## Statement

Let S be an unbounded set of positive integers containing 1, with UniqueSSR.
Choose a shortest multiset R(n) for every nonnegative n. Suppose:

- T is a finite set of coins in S;
- every element of T is at most A;
- U is an explicit valid multiset representation of the sum of T;
- U has strictly fewer elements than T;
- every shortest length below A is at most K.

Then the length of R(n) is at most K for every n.

All five conditions remain explicit hypotheses of
`OMA.CoinMaximum489584.global_length_bound_of_shortening`.

## Proof

At any maximum N of a score `L*length(R(n))−n`, the existing maximum-principle
theorem puts every coin at most N into R(N). If N≥A, the squarefree multiset T
is therefore a submultiset of R(N). Every submultiset of a shortest representation
is shortest for its own sum, contradicting the explicit shorter witness U.
Thus every score maximum lies below A.

For a prescribed n, choose L=n+1 and a global score maximum N. Then N<A, so
length(R(N))≤K. If length(R(n))≥K+1, multiplication by n+1 makes its score
strictly larger than the score at N. This contradicts maximality.

The auxiliary lemma `score_maximum_below_of_shortening` packages the first step.
The global bound then follows from the verified existence of maxima and one
natural-number inequality.

## Application interface for the first deviation

For a first nonbinary coin C=B+r with B=2^k and 0<r<B, one can take T to be the
binary digit denominations of C and U to be the singleton C. Every element of
T is at most B, and T has at least two elements. The threshold A in the theorem
may be chosen as B. Every n<B has a binary representation using at most k coins,
giving the required prefix bound K=k.

This application can be constructed by elementary induction on k without
using `bitIndices`; only existence of binary representations and their size
bound are needed. Those hypotheses are not silently discharged in the new
formal theorem. The theorem also does not supply the still-missing implication
from bounded shortest lengths to bounded denomination gaps.
