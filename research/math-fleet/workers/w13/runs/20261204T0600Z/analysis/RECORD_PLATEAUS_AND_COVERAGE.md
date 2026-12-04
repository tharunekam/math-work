# Gap endpoints as consecutive records of the shifted divisor function

Let \(f(m)=m+\tau(m)\) for positive integers \(m\), and let
\(R(j)=\max_{1\le m<j}f(m)\) for \(j\ge2\). The zero predecessor
contributes zero to the canonical problem, so it does not change the
maximum at the endpoints considered here. Write \(r_1<r_2<\cdots\)
for the indices of strict records of \(f\). Ties retain the earlier
record. There are infinitely many records because \(f(m)>m\).

For every \(n\ge7\), the following equivalence gives a test at
successive records:

\[
 R(n)\le n+2
 \quad\Longleftrightarrow\quad
 \text{there is an }i\text{ with }r_{i+1}=n
 \text{ and } f(r_i)=n+2.
\]

The equivalence concerns the actual divisor function. The special
record transition has not been exhibited or ruled out for all large
indices. The unconditional gap bound below has a strict Lean receipt.
The companion record source verifies the wheel-based equivalence and
plateau claims under its explicit hypotheses. Other deductions in this
note are ordinary mathematics.

## A universal record-gap bound

Every even \(u\ge6\) has at least four divisors, namely the distinct
integers \(1,2,u/2,u\). For even \(n\ge8\) this gives
\(f(n-2)\ge n+2\). For odd \(n\ge7\) it gives \(f(n-1)\ge n+3\).
Hence \(R(n)\ge n+2\) throughout \(n\ge7\). An endpoint satisfying
\(R(n)\le n+2\) must be even, must satisfy equality, and is itself a
strict record because \(\tau(n)\ge4\). Its previous strict record
therefore has value \(n+2\). Conversely the value of a strict record
is the running maximum immediately before the next one. This proves
the stated equivalence without the large wheel hypothesis.

In fact every pair of consecutive records \(r<r'\) with \(r\ge7\)
satisfies the unconditional gap bound

\[
 r'-r\le\tau(r)-2.
\]

For even \(r\) one has \(\tau(r)\ge4\) directly. For odd \(r\),
the strict record and the preceding inequality \(R(r)\ge r+3\)
give the same bound. Thus \(s=f(r)-2\ge r+2\). If \(r'>s\), no
larger record has appeared by \(s\), so \(R(s)=f(r)=s+2\).
The preceding characterization makes \(s\) a strict record, contrary
to \(r<s<r'\). This proves the gap bound. Its equality case is exactly
the desired type of endpoint. The finite certificate interval of the
record at \(r\) reaches the next record precisely when the stronger
integer inequality \(r'-r\le\tau(r)-3\) holds.

For \(s>97,368\), equality requires \(f(r)\equiv2\pmod{360360}\)
by the prior wheel theorem. Thus all large records outside this score
class already satisfy the stronger inequality. This localizes the
missing unit to a specific score class. It gives no strict bound at
every remaining record in that class.

## Forced values on the plateau

If \(n>97,368\) and \(R(n)\le n+2\), then \(W=360360\mid n\) by the prior merged wheel
theorem. For \(j=2,4,6\), the number \(j\) divides \(n-j\), and
\(j^2<n-j\). All divisors of \(j\) and their distinct complements
in \(n-j\) give \(\tau(n-j)\ge 2\tau(j)=j+2\). The endpoint
hypothesis supplies the reverse bound. Consequently

\[
 f(n-6)=f(n-4)=f(n-2)=R(n)=n+2.
\]

In particular, \(R(j)=n+2\) for every \(n-5\le j\le n\). Also
\(\tau(n)\ge\tau(W)=192\) by containment of divisor sets. The three equal values may be later ties
of an earlier record. Their positions are not identified as record
indices in the argument. [Wheel theorem and exact source provenance](search/NECESSARY_WHEEL_PROVENANCE.json)

The new record raises \(R(n+1)-R(n)\) by exactly \(\tau(n)-2\), at
least 190. For \(n>W^2\), complementary pairing at \(W\) gives
\(\tau(n)\ge384\), improving the jump to at least 382. The endpoint
itself then certifies failure at every integer from \(n+1\) through
\(n+\tau(n)-3\). A long plateau followed by a large jump is therefore
a necessary pattern at a gap.

Some modular branches force an earlier tie in the same plateau. In
residue 13 modulo 17, \(510\mid n-30\), and \(2\tau(510)=32\) is
exactly the budget at shift 30. Thus \(f(n-30)=n+2\) and the running
maximum is constant for its final 30 arguments through \(n\), whenever
\(n>75,168,930\). In residue 14, \(238\mid n-14\) and
\(2\tau(238)=16\), yielding 14 arguments. For an odd multiplier
\(n/W\equiv3\pmod8\), \(16\mid n-8\) and \(2\tau(16)=10\), yielding
eight. Each conclusion uses a positive predecessor and a strict square
cutoff for the displayed baseline. [Verified modulo-17 branch hypotheses](MOD17_BRANCH_PRIME.md)

## What existing record and short-interval theorems provide

Mian and Siddique associate to every \(m\) the excluded integer interval
\([m+1,m+\tau(m)-3]\). Starting with coverage through \(C\), they
advance to the largest available right endpoint from witnesses
\(m\le C\). Their certified chain covers \(24<n\le10^9\). They
identify indefinite overlap as the unproved step in an earlier
withdrawn argument. With exact divisor counts the recurrence is
\(C\mapsto R(C+1)-3\) whenever it extends the coverage. An eventual
strict advance would prove eventual coverage, and the recurrence
alone supplies no such advance. [Mian and Siddique, Sections 2–3](https://arxiv.org/html/2608.17880v1)

Erdős and Hall's Theorem 1 gives the asymptotic
\(\sum_{j<x}\max_{0\le i<h}\tau(j+i)\sim h x\log x\) for each fixed
positive integer \(h\), and for \(h\to\infty\) with
\(h=o((\log x)^{3-2\sqrt2})\). The sum permits exceptional windows,
including a window immediately preceding a particular record. Even
a lower bound on an unweighted maximum in one specific window must
be compared with the distance to its right endpoint. For a window of
length \(h\), a maximum exceeding \(h+2\) suffices, while a smaller
maximum can also suffice when attained closer to the endpoint.
[Erdős and Hall, *Values of the Divisor Function on Short Intervals*, Theorem 1](https://www.renyi.hu/~p_erdos/1980-46.pdf)

Lau's Theorem 1.3 gives a precise limitation on proposed uniform growth
in *fixed* windows. For some constant \(C\) and infinitely many \(N\),
\(\Omega(N-k)\le C\log k\) holds simultaneously for \(1<k<N\).
For each fixed \(h\), take \(N>h+1\) and \(k=2,\ldots,h+1\). Since
\(\tau(m)\le 2^{\Omega(m)}\), the maxima on these arbitrarily late
length-\(h\) windows are bounded by \((h+1)^{C\log2}\), independently
of \(N\). Thus fixed-window maxima do not tend to infinity uniformly
with location. The polynomial bound can exceed the linear threshold
\(h+2\). In the reverse direction Lau's Proposition 1.4 provides a
large value of \(\Omega(N-k)\) for every large \(N\), but its exhibited
predecessor is a power of two. At \(2^a\), \(\Omega=a\) and
\(\tau=a+1\), which explains why that lower bound supplies no required
large divisor count. [Lau, Theorem 1.3 and Proposition 1.4](https://arxiv.org/html/2604.15042v3)

Erdős, Sárközy and Pomerance prove that \(f(a)=f(b)\) for infinitely
many pairs of distinct arguments. Their corollary does not prescribe
the two gaps, the third tie, the value of the previous maximum, or
the strict record following the ties. It therefore gives no endpoint
with the required plateau. [Erdős, Sárközy and Pomerance, *On Locally Repeated Values of Certain Arithmetic Functions, I*, p. 320](https://math.dartmouth.edu/~carlp/PDF/49.pdf)

The cited results leave two concrete alternatives. A construction
needs one consecutive pair with \(r_{i+1}=f(r_i)-2\) above the proven
cutoffs. A disproof by records needs to exclude that exact transition
at every remaining large record, in addition to the intervening
finite region. The mean maximum, occurrence of unpositioned collisions,
and existence of bounded local blocks do not settle this universal
question.

Hughes's modular work gives complementary restrictions on possible
endpoints, including a finite reduction to 41 residue classes and
additional finite searches. The root worker's direct comparison found
that those 41 classes survive the modulo-17 and modulo-19 fixed-offset
tests already in use. The restrictions on the score class and on the
length of a plateau are necessary implications. They do not supply a
new elimination of one of Hughes's 41 classes. Hughes also reports a
stronger density bound for the full candidate set than the elementary
fixed-prefix bound in the companion counting note.
[Hughes, problem 647 reduction and scope](https://github.com/scottdhughes/erdos647-proof-chain)

## Verification of the quantitative bound

The declaration `W13RecordPlateau.consecutive_record_gap_le` proves
\(s-r\le\tau(r)-2\) from \(r\ge7\) and the exact consecutive-record
definition. It uses no wheel hypothesis. I compiled the exact frozen
record source with a short extension inserted before its namespace
end. The receipt records exit zero with unchanged bytes and standard
axiom closure in 31.938236592002795 seconds. The independently verified
base remains available as its own source, and the status file specifies
the exact byte composition of the extension. [Original record source](RecordPlateau.lean) · [Extension](RecordGapExtension.lean.inc) · [Exact composition and hashes](RecordGapExtension.status.json) · [Checker receipt](RecordGapExtension.receipt.json)
