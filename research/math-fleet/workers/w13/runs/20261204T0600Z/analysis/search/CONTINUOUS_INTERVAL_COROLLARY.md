# A bounded consecutive-integer corollary

**Every integer \(10^{24}\le n<1000000000392979441335480\) fails the
Erdős 647 endpoint inequality.** This is an inference from an existing
Lean theorem and independently replayed external integer certificates.
The complete finite interval was not checked by the Lean kernel. It
does not resolve the original unrestricted existence question or extend
a contiguous exclusion from the origin up to this interval.

Let \(W=360360\), \(a=2775002775002775003\), and
\(b=2775002776093294042\). The initial run, the eleven stopped-run
chunks plus their separate shift-five rejection, and the 53 continuation
chunks disqualify every \(Wt\) with \(a\le t\le b\). These are
1,090,519,040 consecutive *multipliers*. Independent replays checked all
congruence classes and direct divisor lists. Their scopes and the single
follow-up are documented in [CONTINUATION.md](CONTINUATION.md),
[the initial review](../../runtime/WITNESS_SEARCH_REVIEW.md),
[the extension review](../../runtime/WITNESS_EXTENSION_REVIEW.md), and
[the continuation review](../../runtime/WITNESS_CONTINUATION_V3_REVIEW.md).

The prior merged theorem
[`OMA.R_Erdos647_erdos_647_R3.necessary_wheel`](https://github.com/lefttosolve2/open-math-agents/blob/a646b50a9e4bdf9359aaad18bb3d772f484d2cc7/reductions/Erdos647.erdos_647.R3.lean)
says that if \(n>97368\) and
\(\tau(n-k)\le k+2\) for every \(0<k<n\), then \(W\mid n\).
The canonical `Good n` inequality implies these shift inequalities by
the hosted `good_iff_shift` adapter and `ArithmeticFunction.sigma_zero_apply`.
That adapter establishes even the endpoint \(k=n\); the wheel theorem
only requires \(k<n\). Exact upstream hashes, hypotheses and scope are
recorded in [NECESSARY_WHEEL_PROVENANCE.json](NECESSARY_WHEEL_PROVENANCE.json).

Suppose an integer in the displayed half-open interval satisfied `Good`.
The strict threshold \(n>97368\) holds. The wheel theorem then yields
\(n=Wt\), and exact multiplication gives

\[
W(a-1)=999999999999999999720720<10^{24}\le Wa
=1000000000000000000081080,
\]

\[
Wb=1000000000392979440975120,
\qquad W(b+1)=1000000000392979441335480.
\]

Since \(W>0\), the lower and upper endpoint guards imply \(a\le t\le b\),
contradicting the replayed multiplier coverage. The interval therefore
contains exactly **392,979,441,335,480** disqualified integers. The
first untested wheel multiple is the excluded right endpoint.

The wheel necessity and thirteen fixed shift filters are prior work;
the raw computational receipts have not been altered to broaden their
claims. The prior GPU repository reports a contiguous search through
\(10^{22}\); upstream PR 44884 describes a separate interval beginning
at \(360360\cdot10^{18}\). A targeted search did not identify this
exact interval in prior indexed material. No claim to priority is made.
The independent mathematical bridge review is in
[NECESSARY_WHEEL_BRIDGE_REVIEW.md](../../runtime/NECESSARY_WHEEL_BRIDGE_REVIEW.md).
