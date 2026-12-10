# Original-gap mass at assigned powers of four

Session `sess-20261210-0036-cca8`. Finite support for the open Erdős 1191(i) bounded-positive-means problem. This packet connects the earlier integer assigned-horizon certificate (42) to the distinct original-gap sum in the finite part of (43). It uses actual marked endpoints and natural proxy weights. No registered target is claimed.

## Result

For positive marks \(a<y\) in the original consistent endpoint code \(b\), set
\[
 w_D(x)=\lfloor\sqrt{\lfloor D^2/x\rfloor}\rfloor,
 \qquad h(y)=\min\{4^j:y\le4^j\}.
\]
For a finite set \(E\) of such ordered pairs, let \(E_N\) contain exactly those pairs with \(h(y)=N\), and put
\[
 G_N=\{y-a:(a,y)\in E_N\},\qquad
 T_N=\sum_{d\in G_N}\lfloor\sqrt{\lfloor N/b(d)\rfloor}\rfloor.
\]
Every label is positive, at most \(N\), and has \(b(d)>0\). Equality of two positive differences recovers both marked endpoints by consistency; the map to \(G_N\) is injective. Thus \(T_N\) counts the actual distinct original labels and is bounded by the full endpoint sum.

The final theorem `AssignedHorizonMassCCA8.assigned_four_power_mass` assumes only consistency, increasing marked pairs, and the cap \(y\le4^J\). For any natural \(D,J\), it proves
\[
 4^J\sum_{(a,y)\in E}w_D(a)w_D(y)
 \;\le\;4D^2\sum_{N\in h(E)}(4^J/N)\,T_N,
\]
where \(h(E)\) denotes the occupied horizons (image of the upper endpoints). Every division by \(N\) is exact because the assigned index is at most \(J\). For \(D>0\), ordinary rational division by \(4D^2\,4^J\) gives
\[
 \frac{1}{4D^2}\sum_{(a,y)\in E}w_D(a)w_D(y)
 \;\le\;\sum_{N\in h(E)}\frac{T_N}{N}.
\]
The compiled Lean theorem is the denominator-cleared natural inequality, including the harmless zero-scale case. The displayed rational consequence is its mathematical interpretation.

## How the proof works

1. `proxy_weight_upper` proves \(xw_D(x)^2\le D^2\), including \(x=0\) with natural division. For \(0<x\le D^2\), `proxy_weight_lower` proves the strict reverse estimate \(D^2<4xw_D(x)^2\). Hence positive normalized proxy weights are within a factor two of reciprocal square roots in that range.
2. The existing (42) gives \(N^2\le16ay\,\operatorname{isqrt}(N/a)^2\) for \(0<a\le y\le N<4y\). Multiplying by \(u^2v^2\) and using \(au^2,yv^2\le D^2\) yields \(Nuv\le4D^2\operatorname{isqrt}(N/a)\). The actual label identity \(b(y-a)=a\) is derived from the unchanged endpoint-code predicate.
3. The finite pair/image sum is reindexed by distinct gaps using `WeightedSidonBridgeC022.marked_gap_endpoints`. No uniqueness premise is added to the registered consistency assumptions.
4. `pairMass_fiberwise` partitions the entire low-pair mass by assigned horizon. `assigned_proxy_horizon_sum` works for any assignment in the required half-open intervals and any common multiple. The constructive least-power assignment and its divisibility certificate then give the final specialization.

## Why the factor four is sharp for this finite statement

For \(m=2^k\ge2\), choose \(a=(m+1)^2\), \(y=(m+2)^2\), \(D=(m+1)(m+2)\), and \(N=4m^2\). This is exactly the least power of four above \(y\): \(m^2<y\le4m^2\). The proxies are \(m+2\) and \(m+1\), while \(\operatorname{isqrt}(N/a)=1\). Take the single-gap code \(b(y-a)=a\) and zero elsewhere. Its only marks are \(a,y\), so consistency holds directly. The ratio of \(Nw_D(a)w_D(y)\) to \(D^2\operatorname{isqrt}(N/a)\) is
\[
 \frac{4m^2}{(m+1)(m+2)}\longrightarrow4.
\]
The same example applies to a single occupied horizon and to the full sum. This sharpness argument is a mathematical note, not an additional Lean declaration.

## Scope and provenance

The [polarized argument](../../endpoint-gap-involution/sess-20261209-1418-polarized-9c42/polarized.md) supplied the original weighted-incidence derivation, with prior W96, 3727, 6b31 and e7c4 work. The [completed c022 finite incidence packet](../../weighted-incidence/session-c022/README.md) supplies the marked-gap bridge and complementary (38)–(39) results. The [earlier assigned-horizon packet](../../assigned-horizon/session-cca8/README.md) remains historical evidence for the original flat-module import. Its two proof bodies are byte-identical after the sole import-line adjustment in this packet.

The new files are `lemmas/AssignedProxyWeightCCA8.lean` and `lemmas/AssignedHorizonMassCCA8.lean`. The compatibility edit changes `import EndpointGapInvolution3727` to `import lemmas.EndpointGapInvolution3727`, sharing the exact module identity already used by c022. No original endpoint or c022 source was modified. These theorems concern the original low-pair gaps, disjoint from the separate c022 long-output transport.

The proof does not establish the asymptotic lower bound on retained pair mass in (41), the analytic regularity estimates, or an offset small enough for the existing polynomial isolation theorem. The current weighted argument needs \(\kappa>(v-\alpha)/2\), whereas the isolation range requires \(\kappa<(r-1)/2\) with \(r\le v\) and \(\alpha<1\). These intervals are disjoint. The registered H2 and full Erdős 1191(i) remain open.

## Native verification

The [complete first native packet](native/README.md) covers the two new modules, the compatible prior helper and the two unchanged dependencies. All five compiled with `-DwarningAsError=true`. Both new files produced empty compiler stdout and stderr. All 38 [fresh named axiom reports](native/audit/stdout.log) use only allowed axioms or none; exactly 18 are new public theorems, two are earlier compatibility-preserved theorems, and 18 belong to the untouched dependencies. All five [module kernel replays](native/kernel-replay/modules.json) exited zero. These were individual target-module replays in the imported environment, not a fresh rebuild of every transitive Mathlib dependency.

The [first scalar attempt](native/attempts/initial-scalar/stdout.log) is retained alongside the corrected clean output. Its three issues were a rewrite under a root, an unused simplifier argument under strict warnings and a core-only field-notation mismatch. The theorem statements did not change. [Original compiler and package pins](native/setup/pins.json), source snapshots, exact commands, raw streams, exits and object fingerprints are recorded. The original Linux Lean 4.33.1 archive digest matched; all nine locked package revisions matched the Formal Conjectures manifest. The five needed official Mathlib module closures supplied 831 cached files.

The [independent source review](independent-review.json) and the [source-to-receipt comparison](receipt-bindings.json) distinguish the mathematical review from the compiler and kernel results. The canonical proof source commit is [704ddf63](https://github.com/tharunekam/math-work/commit/704ddf6335a6c3bf682eb8f70ea6cfc6a2941a88). The earlier integrated candidate named in the review has the same five source blobs; the shared commit also preserves a concurrent worker's separate claim.
