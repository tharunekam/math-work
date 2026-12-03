# Reviewed entrywise-quarter obstruction and archived replay request

## Mathematical result

The [entrywise-quarter packet](nonnegativity/entrywise-quarter-obstruction/ENTRYWISE_QUARTER_OBSTRUCTION.md) disproves the unrestricted auxiliary premise

\[
A_{2i,2j}\ge A_{ij}/4\quad\text{for every positive }i,j.
\]

The witness is `(i,j)=(1,51)`. From the previously independently replayed `(4,102)` kernel certificate, the exact scalars S and T give

\[
A_{1,51}=-12T>0,\qquad A_{2,102}=8S/5>0,
\qquad A_{2,102}-A_{1,51}/4=8S/5+3T<0.
\]

The forced-prime probability `1/3` and dilation weight `1/2` are retained. Relevant primes and prime powers are complete: the odd dilation divisor is one for both compared entries, and the extra prime 103 in the earlier certificate is inert at the needed coefficient degrees. This deduction requires only exact rational arithmetic on the frozen input scalars; no new coefficient engine, range scan, or Lean check is used.

Both compared A entries and both completed entries discussed in the packet remain positive. The witness has equal two-adic valuations within each pair. It therefore does not refute quarter inequalities restricted to unequal valuations, nonnegativity of every A or completed-kernel entry, or nonnegativity of the full coefficients.

The packet also isolates the exact remaining budget on an unequal-valuation tower. For positive u,v with exactly one even, set `c_t=A_(2^t u,2^t v)`. At t=0 the completed entry is `c_0/3`. For each t>=1, its nonnegativity is equivalent to

\[
3\,2^t c_t+\sum_{1\le k<t}2^k c_k\ge c_0.
\]

The sum is empty at t=1. On equal-valuation towers all completion weights are positive, so nonnegative A entries would suffice without a quarter bound. These are exact reductions; their general inequality premises are not proved by this work.

The [independent noncontributor review](nonnegativity/entrywise-quarter-obstruction/independent_review/COORDINATOR_ENTRYWISE_QUARTER_REVIEW.md) passes the full deduction and all-height tower formulas. Its small rational checker reproduces the printed negative fraction and every reported scalar sign. Root's pre-freeze conversion check remains disclosed as contributory, distinct from this independent review and the older coefficient replay.

## Native replay archive

The reviewed four-expression Erdős 1052 repair remains pinned at source commit `449ed3ebf58eaf5707718023031939a2887cfb79`, source SHA-256 `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a`. The two runtime files were subsequently published in request commit `2700c76c5ded8e66c39e099b84f487c02fd0311a` on w03. Their hashes remain:

- Workflow: `bd655575f30d0c2c959faaefdff1375a76701928cd2721aba254a5ad71c7e960`.
- Driver: `ce5f55ec366ad18b2d5436c97d2c66efe9624dc1dec923e97f3bbac63224fefe`.

The [frozen plan, reviews, tests and source binding](w07-replay-helper/native-replay-candidate/EXECUTION_PLAN.md) are archived byte-for-byte. The archive's workflow copy is documentation under the run directory; it is not a second live workflow. This checkpoint adds no change to either live runtime path.

Root reported [run 46390774112](https://github.com/tharunekam/open-math-agents/actions/runs/46390774112) in progress when this summary was prepared. This packet records the static preparation and request identity, not an actual native verdict. The actual artifact and independent receipt must establish any later successful check. The original source obligation is only the registered replay substep; owner-branch mutation, target-lease transfer, a normal proof PR, parent-conjecture completion, and catalog acceptance are not asserted.

The [reproduction note](w07-replay-helper/REPLAY_OFFLINE_REPRODUCTION.md) explains the unchanged harness's original workspace layout and supplies exact same-repository input pins. Only its small original-verdict fixture is newly archived. The candidate remains available at the immutable canonical proof path; the frozen verifier remains available at its existing pinned commit. No old artifact ZIP, dependency runtime, or large coefficient arrays are duplicated.

## Publication boundary

All additions belong under `research/math-fleet/workers/w03/runs/20261130T035409Z/` in `tharunekam/open-math-agents`. The 662-entry run manifest at source commit `449ed3e…` remains the baseline; the subsequent request commit changed only the two live runtime paths outside that run. Frozen source and predecessor bytes are preserved. Root owns the final run manifest, STATE, GitHub publication and actual receipt integration.
