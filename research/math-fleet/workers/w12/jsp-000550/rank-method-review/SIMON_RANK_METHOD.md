# Review of the pinned number-field 2-descent

The large-prime random local test **can reject a locally soluble quartic**.
Such a rejection can decrease the computed Selmer dimension and invalidate
a claimed rank upper bound. On the number-field entry point
`bnfellrank`, setting `LIMBIGPRIME=0` sends every finite prime to the
deterministic local routine. Changing `MAXPROB` alone does not establish
correctness of a negative result. No rank for the target curve is
established by this review.

## A false rejection with the default 20 trials

In `ell.gp` lines 739–785, `nfqp_solublebig` tests the constant and
leading coefficients, tries up to `MAXPROB` samples, and recurses on
roots of a reduced polynomial. A soluble fiber with nonzero square
residue need not be one of those roots. If the samples miss such fibers
and the root branches fail, line 785 returns zero. Lines 845–853 pass
zero to the everywhere-local test as an obstruction; in the general
descent lines 1797–1805 then add the mask to the nonsoluble list.
Known nonsoluble masks are used again when combining classes.

The unmodified source gives a reproducible example over
$K=\mathbb Q(\sqrt2)$ at the first PARI prime above 31. Set
$$
 f(X)=(X-5)^2(3X^2+2X+13)+31 .
$$
Since $f(1)=319\equiv 3^2\pmod{31}$, Hensel gives a local point with
$X=1$. With PARI/GP 2.17.2, `setrand(174)` and the default
`MAXPROB=20`, the large-prime routine returns 0. The deterministic
routine returns 1. This test concerns the local subroutine; the example
does not assert that the target rank run encounters this particular
quartic. Raising the trial count is a probability change. The source's
deterministic path tests both projective charts and traverses complete
residue systems when its local lemmas require refinement (lines
331–349, 622–706, 799–821). A deterministic run can still be costly
at a high-residue-degree prime.

## Number-field structures whose data matter

The pinned Sage source commit is
`a80cb5260dcf375e17f1923aea15ced01714d024`.
The number-field program `ell.gp` has SHA256
`f137f61c596b4d86c72c294b46bccb8743beac55e5373d74ec7265baaf708800`.
Its two executable calls to `bnfinit` are at lines 1237 and 1946.
Line 42 is a documentation example. The separate rational-base-field
program `ellQ.gp` is loaded by the Sage wrapper but is not the rank
entry point for this sextic field.

| Field data | Where used | Effect on an unconditional calculation |
|---|---|---|
| Supplied base field $K$ | The Sage wrapper constructs it at `gp_simon.py:109`; `bnfellrank` takes it as an argument. The general descent uses its S-units, fundamental units and squareclass coordinates at `ell.gp:1550` and 1574–1586. | Use a fully certified base BNF, or separately establish the class/unit data and their identification with the data used. The cover's existing base-field driver calls `bnfcertify(bn)`. A new wrapper-created BNF is a separate computation. |
| Absolute presentation of the cubic 2-division extension $L/K$ | `ell.gp:1946` builds `bbnf=bnfinit(rnfeq[1],1)` when the cubic has no root in $K$. Lines 1535–1557 use its S-class parity and units to enumerate the global classes. | Completeness of the global Selmer search depends on this structure. Certify this BNF or prove the required class/unit data independently. For the target $E_{43}$, exact factorization over $K$ has degrees $[3]$, so this extension has absolute degree 18. |
| Auxiliary quadratic norm extensions of $K$ | `ell.gp:1237` in `bnfqfsolve2` builds one when invoked with nonsquare `aleg`. Its class group/S-units find a solution of a conic. Calls are conditional, e.g. lines 1298, 1326, 1413; `flag3=0` bypasses this implementation. | Full BNF certification makes its class/unit data unconditional. On a *successful witness-only call*, the exact nonzero conic solution suffices independently of the search assumptions: its equation is verified at lines 1264–1269 and 1446–1459. Failure to find a norm solution is an exception at line 1258, not an accepted local obstruction. A failed/unfinished run supplies no rank bound. |

PARI's `bnfinit(P,1)` requests algebraic unit data. It does not certify
them. Full `bnfcertify(bnf)` (default flag zero) removes the GRH
dependency. The weaker nonzero-flag certification only gives a
class-group quotient and does not certify the units. The stock wrapper
does not call `bnfcertify` on the field structures it creates.

## Rank bounds and returned points

For the target, the irreducible 2-division cubic means
$E(K)[2]=0$. In the general descent `m1` counts independent classes
represented by points, while `m2` counts the 2-Selmer dimension.
When the global squareclass enumeration and local decisions are
correct, `m1 <= rank <= m2`. The upper conclusion uses the Kummer
injection; finiteness of the Tate–Shafarevich group is unnecessary.
Point verification at lines 1885–1890 checks the equation; the
independence assertion comes from the independent descent classes.
A fresh check of the point classes can certify the lower bound
separately from the global completeness calculation.

There is an important difference between `m1` and the printed first
return value. At lines 1871–1882, if `m2-m1` is odd, the program adds
one to the lower bound, invoking the expected square order of Sha.
That increment requires an additional parity justification (e.g. the
suitable finiteness of the 2-primary part of Sha) or a new independent
point. The code has no such check. Use the raw witnessed `m1` or
independently verified points when interpreting an unconditional
lower bound. `LIM1`, `LIM3` and `LIMTRIV` limit point searches;
an unsuccessful such search is not by itself a local obstruction.

For completeness, with one rational nonzero two-torsion point the
different isogeny branch returns the combination of two isogeny-Selmer
dimensions at line 1191, whose free-rank upper bound is
`n2+np2-2`; it too conditionally raises the lower count on an odd gap
at lines 1136–1177. With full rational two-torsion the complete
branch returns the full 2-Selmer dimension; its free-rank upper bound
subtracts two, as printed at lines 2097–2116. These branches do not
apply to $E_{43}$ as supplied.

The source locations above use
`../../root/pari-simon/ell.gp` and `../../root/pari-simon/gp_simon.py`.
The pinned digest list is `../../root/pari-simon/upstream-manifest.json`.
Reproduce from this directory:

    gp -fq ../../root/pari-simon/ell.gp local_probe.gp
    gp -fq ../../general/norm43_field.gp ../../general/norm43_elliptic.gp dispatch_probe.gp

The second command emits the field and curve receipts followed by the
two-division factor degrees. Upstream source files were read without
modification.
