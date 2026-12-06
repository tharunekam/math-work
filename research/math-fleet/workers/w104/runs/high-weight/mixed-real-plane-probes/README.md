# Mixed real-plane saturation and targeted off-real probes (W104/W23)

This independently combines the earlier real-output profile and all-direction affine-plane closure. It is a new ordinary derivation and alternative certificate search, not a new registered theorem, claim of literature priority, or replacement for the in-flight canonical degree-26 kernel join.

Let K=GF(q), L=GF(q²), q=2^m, σ(x)=x^q, T(x)=x+σ(x). Let f(x)=x^d be a unit power and D(x)=f(x)+f(x+1). The normalized pair {x,x+1} is counted once. Characteristic two, f multiplicative, and f∘σ=σ∘f are the only field identities needed.

## 1. Exact real-output reconstruction by two trace slices

Enumerate pairs in T=0 and T=1 (q/2 each). Their derivative outputs belong to K: σ fixes each endpoint of a trace-zero pair and exchanges the endpoints of a trace-one pair. Any bin containing three distinct pairs is already a six-input certificate.

Suppose a remaining pair {x,x+1} has D(x)∈K and T(x)=t∉{0,1}. Set v=x/t and w=(x+1)/t; both have trace one, and v+w=1/t∈K\{0,1}. Since D(x) is fixed by σ,

  f(x)+f(x+1)=f(x+t)+f(x+1+t).

Divide by f(t) to obtain f(v)+f(w)=f(v+1)+f(w+1), so D(v)=D(w). The two distinct trace-one seed pairs therefore collide. Conversely each collision of two trace-one pairs v,w supplies the affine plane P={v,v+1,w,w+1}, and the two directions a=v+w, v+w+1 in K give two normalized planes P/a whose derivatives are in K. Frobenius exchanges the normalized endpoints arising from conjugate original inputs, so their two equal outputs are fixed. Every real pair with trace outside {0,1} occurs in exactly one such collision/direction construction: the original t is determined by the pair and the normalized trace-one pairs by division by t. Deduplication by actual normalized pairs is safe even without using uniqueness. This is the previous norm-profile theorem expressed directly in trace-one pair coordinates.

## 2. Mixed fibres give saturated off-real targets

After passing the exact real capacity test, any real fibre with one base pair x,x+1 and one trace-one pair y,y+1 is an affine plane P. Set r=x+y; σ(r)=r+1. Its cross outputs are

  b_r=(f(x)+f(y))/f(r),
  b_(r+1)=(f(x)+f(y+1))/f(r+1)=σ(b_r).

Both associated normalized planes P/r and P/(r+1) consist of four distinct inputs, in two normalized pairs at their respective output. If b_r is real, real capacity implies those two normalized planes coincide, hence the nonidentity scalar (r+1)/r stabilizes P. Its multiplicative order is odd. On nonzero elements it acts freely; if 0∉P its order would divide 4, impossible. If 0∈P its order divides 3, hence equals 3 and P is a scalar multiple of GF(4). The mixed plane contains 0 and 1 in this case (the trace-one pair cannot contain 0), so P=GF(4). This exceptional case is already covered by the real histogram. Otherwise b_r and b_(r+1) are distinct and non-real.

If two mixed planes yield the same non-real b but distinct normalized planes, their union supplies at least three distinct normalized pairs, hence six inputs. Otherwise each off-real b reached by closure is a saturated target: any additional normalized pair found at b immediately proves uniformity ≥6. This is an exact witness implication, with no random-distribution assumption.

One can enumerate the q seed pairs in O(q) field operations, generate O(q) off-real targets after real-capacity screening, then probe a deterministic distinct sequence of at most 16q normalized pairs per surviving candidate. A hash-map implementation needs O(q) target storage; this reference implementation instead uses O(q²) log tables and timestamp arrays for speed and is not intended beyond the tested field sizes. A probe timeout or negative probe result is NOT an exclusion. The odd stride modulo q²/2 ensures probes do not repeat. No universal bound on the required number of probes is claimed.

## 3. Exact degree-26 result

All 1,719,900 unit Frobenius-orbit representatives were enumerated. Subfield filtering retains exactly 79,170, exact real screening retains 379, collision of mixed planes directly rejects 2, and third-pair probes reject 352 more. All 354 have exact six-input original-field witnesses. The remaining 25 coincide element-for-element with the earlier authenticated positive_normalized list in runs/degree26-census/replay-47604186021.json. The 354 negative representatives are closed under canonical inverse, giving 177 reciprocal pairs. Thus this is an alternative complete ordinary exclusion of the residual real survivors (not an independent proof of the 25 positive lower bounds). The probe loop evaluated 8,687,464 normalized pairs total, including survivors. This is a bounded-probe count, not a wall-clock comparison against an early-stopping exhaustive census.

Degree 24 leaves just the inverse representative. Degree 22 leaves exactly its 21 known at-most-four representatives after the same screen. Degrees 10,12,14,18,20 still contain unresolved negatives after the bounded probe stage (the independent exhaustive ordinary classifications already cover them). For n≤22 the program then does a separate full original-field check of the remaining representatives. For n≥24 it prints survivors, rather than claiming their full histograms.

Reproduction (64-bit Linux, C++17):
    g++ -O3 -std=c++17 replay.cpp -o replay
    ./replay 4 22 16 > first.tsv 2> first.log
    ./replay 24 26 16 > last.tsv 2> last.log
    cat first.tsv last.tsv > complete_witnesses.tsv
    python3 independent.py complete_witnesses.tsv
The two executions should yield 841 witnesses (833 targeted probes, eight direct mixed-plane clashes) in eight field models, 5,046 independently replayed original derivative values, with all source planes and probe positions checked. Raw combined witness SHA-256: 107b2f4a69e4bd5e2b766d8fecd902757a9a7e7ce683584d53de9dc4c716c7ae. The local raw archive is retained; the witness rows can be regenerated from committed code and are not uploaded as an additional huge certificate list. All cases are in already ordinarily classified dimensions. Preserve the existing canonical Lean degree-26 verification and parent gates; do not duplicate publication or run a competing large finite-proof workflow.

