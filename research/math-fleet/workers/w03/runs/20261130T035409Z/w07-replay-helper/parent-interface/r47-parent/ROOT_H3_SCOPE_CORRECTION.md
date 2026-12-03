# Correction: the remaining R47.H3 is a uniform large-prime bound

Repository: tharunekam/open-math-agents only.

This corrects loose root wording that described the remaining parent
obligation as support existence. Balanced-support assumptions belong to
the accepted R47.H1 replay theorem. The registered remaining H3 is the
conditional uniform bound below; it does not ask for a support to exist.

## Exact registered interface

The authoritative source is
reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.lean,
Git blob 39c3b79102e2499a996e5e54c6b69e6782e95088, SHA256
33ce53c3de1c434b848edb8def0213e5f8ece9f97e6b0a810a2171c0adee0ceb.
Root independently verified the local bytes against that Git-blob identity.
The owner binding records the same source at main
0359fcdc807047ee0eda3b5c83418506e3ac8874 and the accepted checker source.

For every odd natural c whose prime-factor exponents are all at least 2,
there must exist a natural B depending on c alone. The case c=1 is
included. For each natural a>=5 define

    b = 2^a * c,
    u = product over primes p dividing b of (1 + p^(v_p(b))),
    D = 2*b.

For a positive state (x,L), pivot(D,x) is the largest prime factor of x
which does not divide D, using zero when that set is empty. If its value p
satisfies 2<p<L, advance sends the state to (x+x/p,p); otherwise it leaves
the state fixed. Division is natural-number division, exact when the
selected prime divides x. Start from (u,u+1), and let orbit(j) be the first
coordinate after j advances.

The H3 hypotheses are

    orbit(3) < D,
    orbit(v_2(D) - v_2(u)) = D,

where subtraction is the original natural truncated subtraction. The
conclusion is

    card {p in primeFactors(2^a+1) : B < p} <= 1.

These are distinct prime factors. The bound B must be uniform in a for
the fixed c. Checking finitely many exponents, choosing a bound separately
for each a, or proving replay from a supplied balance is not this H3.

## What the existing accepted steps establish

R47.H1 replays an already supplied finite balanced set of admissible
distinct odd primes and proves the exact hitting-time behavior. R47.H2
supplies the corresponding 2-adic cardinality budget. The registered main
reduction has the literal implication H1 -> H2 -> H3 -> its parent H2.

Existing H2 proof bytes have Git blob
cd2a64bef0ab5b5e96c89b95a0ef4f3847aa2023 and SHA256
20c584a40dd2604bc2684b31171139117c2253d61db64d6bf18570d3d974f647,
as bound by the owner handoff. This note is not a new independent native
audit of that H2 proof.

The repaired H1 evidence and its statement guard are unchanged. Statements
that H1 does not construct an arbitrary balanced support remain valid as
limits on H1, but they must not be used to misidentify the registered H3.
Neither H1 acceptance nor this interface correction proves H3 or closes
the parent problem.

## Research and ownership boundary

The source handoff records no tracked H3 claim or assignment at control
48ef88f261290638820b4ce1d4e25aaec68595d0, revision 591, and no canonical H3
proof or PR in its captured repository checks. Its default shard is w04.
Those are point-in-time observations, not a reservation or authorization
to bypass future ownership checks.

Current complementary work is ordinary mathematical analysis of this
exact statement. No H3 target lease, submission, formal proof acceptance,
uniform bound, or novelty is claimed by this correction. Historical
frozen receipts are preserved; current summaries should use the exact
uniform-large-prime formulation.
