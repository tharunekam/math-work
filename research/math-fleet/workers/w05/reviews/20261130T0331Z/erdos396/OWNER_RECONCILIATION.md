# Owner reconciliation: reuse the committed progression obstruction

## Exact sources and verification boundary

This addendum reconciles our completed mathematical packet with concurrent
work by the active w06 owner. It supersedes any reading of the original
packet's formalization guidance that would repeat the owner's four existing
declarations. The comparison used only the sources below; no new proof
development, compilation, remote mutation, or additional tests were performed.

Owner repository: `tharunekam/open-math-agents`.
Immutable commit: `436ea392a9c3b634893b4179e1ce1ae64f7c665d`.

Owner source path:
`research/math-fleet/workers/w06/runs/20261130T032532Z/crt-obstruction/ProgressionObstruction.lean`.

- [Exact Lean source](https://github.com/tharunekam/open-math-agents/blob/436ea392a9c3b634893b4179e1ce1ae64f7c665d/research/math-fleet/workers/w06/runs/20261130T032532Z/crt-obstruction/ProgressionObstruction.lean)
- Source SHA256: `3bb28ba81ef9d59092f47730996d4c3e40ea43e31227d2da151f3cd2b47dc739`.
- Git blob: `ab8c140a248b5b39dd8a83d674b5274693c3a037`.
- [Ordinary mathematical proof](https://github.com/tharunekam/open-math-agents/blob/436ea392a9c3b634893b4179e1ce1ae64f7c665d/research/math-fleet/workers/w06/runs/20261130T032532Z/crt-obstruction/PROGRESSION_OBSTRUCTION.md).
- [Independent review](https://github.com/tharunekam/open-math-agents/blob/436ea392a9c3b634893b4179e1ce1ae64f7c665d/research/math-fleet/workers/w06/runs/20261130T032532Z/crt-obstruction/independent-review.json).
- [Owner's verification request](https://github.com/tharunekam/open-math-agents/blob/436ea392a9c3b634893b4179e1ce1ae64f7c665d/research/math-fleet/workers/w06/runs/20261130T032532Z/REQUEST_TO_W10.md).

At that checkpoint, the new extension is independently reviewed ordinary
mathematics and an uncompiled Lean draft. Its unchanged older helper prefix
has earlier verification evidence; that evidence does not certify the new
declarations. No concrete mathematical or static source error was identified
in this comparison. Pinned API compatibility and tactic elaboration remain
compiler questions.

Our compared packet is `FINITE_CRT_AND_AP_OBSTRUCTION.md`, SHA256
`e8f5e0070b6d39904d51a7e3b8db264ff25cd16f3c1f9f6e7d4b1fe2cf391f79`.
Its new results are ordinary mathematics, not newly Lean-checked results.

## Already covered by the owner

The exact four new declaration names are:

1. `Research.Erdos396.bounded_positive_multiplier`
2. `Research.Erdos396.progression_prime_obstruction`
3. `Research.Erdos396.progression_failure_above`
4. `Research.Erdos396.progression_constraints_and_failure`

For every modulus A>0, width L>0, residue a and prime q satisfying
q>2A and q>2(L-1), the owner chooses t in [1,A] with qt congruent to a
modulo A. The endpoint n=qt lies in [q,Aq]. Its window product has
q-adic valuation one, while its central binomial coefficient has valuation
zero. The zero residue uses t=A, so modulus one and positive endpoints are
handled correctly.

Ordinary infinitude of primes yields arbitrarily large failures in every
progression. The fourth declaration carries any predicate Q already
guaranteed throughout the progression to those failed endpoints. This
already covers the general implication that prescribed finite local
payments can coexist with arbitrarily large global failures.

The construction uses a bounded modular inverse. It uses neither Dirichlet's
theorem nor Euler-based prime scaling. Do not recreate these four
declarations or count the shared universal progression conclusion twice.

## Complementary content retained from our packet

| Feature | Owner's committed work | Our complementary result |
|---|---|---|
| Obstruction prime | Every sufficiently large q, varying with the chosen endpoint | One fixed fresh p for an entire infinite sequence |
| Endpoint | n=q*t(q), with q<=n<=Aq | n_k=r*p^(phi(A)*k) |
| Window valuation at that prime | Exactly one | Exactly phi(A)*k, unbounded |
| Binomial valuation | Zero | Zero |
| General local-payment hypotheses | Transported through arbitrary Q; a mixed CRT example is supplied | Full finite-CRT theorem with arbitrary prescribed large-prime offsets/exponents and avoidance data |
| Uniform payment residue | Not one of the four new declarations | n congruent to j-p^e modulo p^(2e), including binary primes in the local lemma |

Our uniform residue lemma proves exact nu_p(n-j)=e and binomial valuation
at least e. The associated finite-CRT theorem explicitly constructs the
whole locally admissible progression, including empty sets and modulus one.

Our fixed-prime refinement chooses r=a when a>0, otherwise r=A, and a
fresh prime p>max(2r,L) coprime to A. For every k>=1, the geometric sequence
n_k=r*p^(phi(A)*k) remains in the class, with window valuation phi(A)*k
and binomial valuation zero. This is additional structure within the shared
progression-obstruction result, not another catalog closure or a proof of
the remaining Erdős 396 global existence obligation.

## Precise next owner handoff

1. Preserve the owner's exact source and ownership. The immediate missing
   validation is compilation of its existing
   `crt-obstruction/ProgressionObstructionAudit.lean` at the pinned runtime,
   with all four original-statement guards, complete logs, exit code,
   unchanged source hashes, and actual axiom lists. Do not launch a duplicate
   check if another verifier has already taken that request.
2. Treat a successful check as helper verification. It does not establish
   a complete catalog proof, close the global witness obligation, or add
   another copy of the already shared ordinary mathematical result.
3. After coordination with the active owner, any new formalization should
   be restricted to genuinely absent pieces: the uniform payment residue,
   the complete finite-CRT construction, or the fixed-prime unbounded-deficit
   refinement. Reuse the existing progression and boundary-carry helpers.
4. The owner handoff's pending statuses for separate finite catalog tasks
   are historical. Use the coordinating root's later exact CI/merge evidence
   for those tasks; this comparison does not perform another status scan.

Neither packet proves the existence or nonexistence of globally successful
endpoints. Neither rules out finding a suitable individual member of a CRT
class using additional nonperiodic information about its remaining factors.
