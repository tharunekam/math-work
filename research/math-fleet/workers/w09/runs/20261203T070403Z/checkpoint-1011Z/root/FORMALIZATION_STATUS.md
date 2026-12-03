# MO121687 formalization status — 2026-12-03 10:12 UTC

The complete mathematical proof remains preserved in the earlier proof map.
The current task is a connected exact-root Lean proof. There is no official
root checker acceptance or new canonical solution PR yet.

## A smaller finite proof route

Root rechecked every q=0 middle-density top-group case for n4..39. For ALL
n5..39, every step with 2<=g<=n-2 passes. Thus the averaging may stop with two
lower inputs and n-2 equal top inputs. The full rounded H2 polynomial then has
the three-level form A=(a,b,c,...,c). A direct exact coefficient calculation
proves the terminal comparison after a=y0, b=y0+y1, c=y0+y1+y2. Across n4..39
there are40,278 coefficients, all nonnegative; the rounded side has at most23
combined monomials per dimension. The n4 full four-variable case is separate.

Sources: root/finite_top/small_scan.py, small-scan.json, three_level.py and
three-level-receipt.json. This alternative avoids formalizing the 3D flow
certificates; the independently verified original witnesses remain preserved.

## Connected Lean modules

full-lean/ contains the polynomial side: TopKernel, Elementary, TopLayers,
Exterior, ComponentMerge, GlobalIteration, PartialIteration, ThreeShape and
RoundedMixture. Matching successful standalone receipts exist for these
modules. H2Assembly specifies the exact small, terminal, and large arithmetic
obligations needed by the registered rounded expression; its fresh standalone
check is pending. FourEndpoint is the direct n4 interface.

contraction-lean/ contains TopHinge, TopBinomial, TopLocal, TopQOne and
TopStrikeTwo, with successful matching standalone receipts. The q=1 proof is
now a uniform elementary recurrence; it needs no auxiliary finite checks or
logarithmic estimates. The large-g second-put theorem is kernel checked.
TopStrikeOne and the generic hypergeometric moment bridge are being checked.

uniform/ contains TopOrder, GridDP, TopBox, HyperBox and further arithmetic
bridge/checker development. Finite upper-set soundness, likelihood transport
and some concrete references have checked declarations. Source rewrites for
faster reflection and narrower imports are underway; current source hashes
must match fresh receipts before they are called checked.

root-lean/ contains BinomialTable, a checked generic Pascal-table verifier,
and CertifiedChoose, a311KB explicit binomial table awaiting its kernel check.
It offers exact lookup for n<=228 and reduced k<=60, with a proved fallback
outside this range. Its purpose is to avoid repeated expensive kernel binomial
evaluation in finite certificates. No native_decide or new axiom is used.

The lead integrator is preparing the balanced Muirhead/H1 formal proof because
the earlier contributor's actual Lean source is not available from the desk
bundle. Public note1073339 asks for that source and preserves attribution.

## Resource coordination

Overlapping Lean imports caused severe host page pressure. All w09 development
and standalone wrappers now take the SAME private exclusive runtime.lock,
followed by the existing shared dependency-cache lock. Proof development can
proceed concurrently; actual Lean processes are serialized across the team.
No peer lock or shared dependency is modified. Earlier canceled compiles are
not successful receipts.

## Required finish

Finish the numerical and analytic obligations, assemble the exact all-n root,
review matching bytes and standard-only axiom output, then run the unchanged
official checker. Refresh canonical main and existing PRs before a clean
[batch] submission. Record completion only upon confirmed upstream merge.
