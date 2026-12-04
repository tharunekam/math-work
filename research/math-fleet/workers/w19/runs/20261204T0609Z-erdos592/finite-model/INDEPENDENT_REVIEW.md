# Independent scope and model review

Reviewer: worker w19 child `upstream_audit`. This records an independent source review, not a second Lean compilation. The parent or source owner retains the compiler and axiom-audit receipts.

## W19HeightConstraints

Reviewed SHA-256: `8c6d4ae598c0104e8be79b3e3d63bc1225ea6a24979dd943271a549196eeab81`.

The module proves the correct arbitrary-family version of the fixed-chronology maximum criterion. The index family need not be finite; each constrained gap set is a Finset. An eligible point for constraint i belongs to its gap set and is not covered by a constraint of strictly lower target height. The candidate's eligible heights agree at a point because each is at most the other.

`sup_realization_iff` correctly requires positive target heights. Thus an empty constrained set is unsatisfiable, matching the absence of an eligible point. `Realizes` itself includes an attained equality witness, so its equivalence does not silently treat an empty zero-maximum constraint as realized. `criterion_iff_no_lower_cover` is the exact negation of complete coverage by lower constraints. `positive_bounded_realization` raises unconstrained/zero candidate values to one and proves all physical gaps remain in [1,K], preserving all positive prescribed maxima.

This is precisely the maximum-constraint component needed by the synchronous event model. It does not select a legal three-owner chronology, identify an adaptive strategy's selected indices, or prove any Ramsey statement. No semantic correction was requested.

## W19ClockTraps

Reviewed SHA-256: `d9e09723b5acbd9e582f7fc3f8159e51bb5cecaf01e14f5a9af2d0b096e0d592`.

`activeAB`, `activeAC`, and `activeBC` match the finite model's completion-sensitive permissions: terminal AB remains at B; terminal AC and BC return to their first owners only when both C-incident games are terminal. `Ready` requires the actual common owner in both incident games. `Cuttable`, together with `Ready`, enforces active parity and excludes advancing a terminal clock. The nonempty Boolean mask excludes retained events which advance no cut.

`early_ab_end_step` correctly uses oddness of AC's terminal clock. Once AB is terminal, A is ineligible. C can only advance an odd AC clock to an even clock, so C alone cannot reach a strictly later odd terminal AC clock. The invariant extends over arbitrary `Runs`. `coaccessible_ab_end_implies_ac_end` consequently gives the last-endpoint nesting condition at every prefix that still has a successful completion, for arbitrary pair-profile lengths.

`initial_ac_only_deadlock` correctly includes the terminal edge case: even if AC's first cut is already terminal, C cannot finish while BC remains unstarted with a positive terminal bound. No common owner can move after the state (AB,AC,BC)=(0,1,0).

These are the desired synchronous clock lemmas. They do not model asynchronous buffering or assert a complete game-to-clock simulation. No semantic correction was requested.

## W19ThreeSummands

Reviewed SHA-256: `28b29f9be184ef55b8c430212b8fc140b35773973c981207d0a050150ced5829`.

The coefficient expansion counts multiplicity correctly. The nonincreasing exponent order prevents ordinal absorption, and the converse explicitly handles equal-exponent cases. The all-universe equivalence between indecCount=3 and a sorted sum of three omega powers needs no countability assumption.

`ClassD_iff_three_summands` identifies the exponent parameter beta as `omega^(omega^a+omega^b+omega^c)`, not the outer Ramsey target `omega^beta`. Taking a=b=c=0 gives beta=omega^3, the intended first unresolved finite-height exponent. The countable versions propagate countability through the leading omega power and monotonicity of cardinality. The module proves ordinal arithmetic and classification vocabulary only, with no Ramsey conclusion or imported resolution of the open class.

No statement-scope correction was requested.
