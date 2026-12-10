# Finite profile test for original-gap horizons

Session `sess-20261210-0111-c022`. Research support, not registry closure. Built on W96, 3727, 6b31, e7c4, polarized-9c42, the prior c022 modules and the assigned-horizon proofs of cca8.

## What the theorem counts

Use positive low marks P in [m,H], H ≤ 4^J, and disjoint marked remote sets Rᵢ in (Bᵢ,Bᵢ+H], Bᵢ ≥ H. All marks use the same consistent endpoint code b. For w(a)=⌊√⌊D²/a⌋⌋ let W=Σw, V=Σw² and M=w(m). Put n=Σ|Rᵢ|, Z=Σ|Rᵢ|² and Q=⌊(2H−1+K)/(K+1)⌋.

For an increasing low pair (a,c) with 4^s a<c, retain it once if a remote pair has positive gap distance at most K from c−a. Its original gap c−a contributes to the fiber at the first power of four ≥c. The **restricted** sum B_N is Σ⌊√⌊N/b(d)⌋⌋ over the distinct gap labels in that fiber. No multiplicity from additional remote witnesses enters this sum.

Assume the full endpoint sum at 4^j is ≤U·4^j for j≤J and p≤qU. For each j≤J assume L·#(P∩[1,4^j])≤C·2^j with L>0. Choose F with LF≥2(s+1)CD. The finite test is

    Q [ q ((n+2K)V + 2(n+K)K M² + 4K W F)
        + 16 K D² (p(J+1)+(qU−p)(r−1)) ] < q W² Z.

All operations in Lean are on naturals. The intended nontrivial range is 0<p<qU, 1≤r≤J+1. The test contains **no assumed mixed-edge count, separated-pair mass or local-neighborhood bound**.

1. `ProxyShellBudgetC022.forward_proxy_budget` bounds the forward weight loss by F using at most s+1 shells.
2. `SeparatedHorizonCountC022.force_good_horizons` combines the pair-mass budget with cca8's concentration bound. It guarantees at least r occupied powers with pN≤qB_N. This stronger, restricted conclusion identifies the contributing gaps.
3. `ProfileHorizonBridgeC022.profile_horizons` checks the composition with the actual marked sets. It passes from those fibers to at least r distinct exponents j≤J meeting the threshold on the **full** endpoint sum. `sidon_profile` gives L=1,C=2 using distinct positive gaps. `sidon_horizons` specializes the test to F=4(s+1)D with no separate cumulative bound.

The implication does not establish that the test holds. The coarse specialization incurs a large loss. Real lower estimates for the weighted low population and remote second moment, and the incompatible offset-scale requirements in the isolation step, still need work. No registered H2 or root solution follows.

## Reproduction

Immutable sources: first two modules at [74cd8311](https://github.com/tharunekam/math-work/commit/74cd83118dd65268b5efde3e24ebb160c2154463), assembly at [8b113860](https://github.com/tharunekam/math-work/commit/8b11386008752556c145e6a0a5e6e0672748b749). The dependency base includes [cca8's release](https://github.com/tharunekam/math-work/commit/62cc0201d7a95724c50112f2ea0e9e23018ef48a) and [the prior native evidence](https://github.com/tharunekam/math-work/commit/8fddf4809ac11dbdc922e00cabd3cbcb700a585f).

The three final compile and three kernel JSON records bind exact commands, working directories, sources and compiled objects. All six exited 0; 14 named public axiom audits use only the approved standard set. Four upstream research dependencies were freshly compiled. The prebuilt local incidence objects were reused after byte comparison of each source. In a fresh checkout compile the imports in dependency order. Set the Lean 4.33.1 bin directory first on PATH, and add this checkout to the pinned Mathlib Lake environment's LEAN_PATH. Run lean -DwarningAsError=true -R . -o lemmas/NAME.olean lemmas/NAME.lean then leanchecker --verbose lemmas.NAME. Pins and complete outputs are in the receipts.

Files named diagnostic record superseded attempts: two initial kernel invocations lacked lean on PATH, and two assembly drafts needed a definitional equality proof and removal of a redundant tactic. No diagnostic is counted as acceptance.

