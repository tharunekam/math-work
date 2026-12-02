# A350417: certified geometric maxima through width33

This packet proves the exact source-faithful real-coordinate packing maxima for every width1 through33. Each theorem contains both an attainable construction and an upper bound against every legal packing. The intended complete target has61widths, so this is a substantial but explicitly incomplete checkpoint. Widths34..61 still require numerical upper certificates; no canonical submission or acceptance is asserted.

The source-to-grid and earliest-event reductions are checked. The base64 calendar is proved exact, including carry bounds and first-release detection. The stock mask and all79 encoded terminal schedules are linked to their semantic versions by checked equalities. A general packed-check theorem proves that any accepted run is one of those schedules; every listed schedule is horizontally impossible. All61 lower constructions are also checked.

For widths1..20, the actual reference checks are proved true. For21..33, the exact pure-Init arithmetic checks are proved true, individually and in a combined module. FinalAssembly joins these proofs to give `sourceMaxima_through_33`. The theorem `all_source_maxima_of_final_remaining` remains conditional on actual upper checks34..61. This condition has not been discharged in this packet.

All audited source conclusions use only propext, Classical.choice and Quot.sound. The pure arithmetic certificates for21..33 use only propext. No native-decide axiom, assumed numerical count, C++ witness list or resource-limit result substitutes for a kernel proof.

## Reproduction

Use pinned Lean4.33.1 and Mathlib revisions in STATUS.json. Run `python3 build.py --lean /absolute/path/to/lean --dep-path <colon-separated-Mathlib-and-package-build-directories>`. The15source modules compile sequentially in dependency order, into a new build directory. The combined MiddleChecks source peaked at about2.34GB during its actual run, so the default per-process Lean memory setting is3072MB; do not run additional large compilers alongside it. A separate importing FinalAssembly then checked in1.52seconds. The included component archives retain per-width timings and audit logs.

This native module layout is the research build format. Canonical submission still requires ordinary plain-import formatting, normal lint, time/file-size limits, legitimate ownership and the maintainer-directed correction of the currently flagged statement. A local width7 control passed ordinary formatting and kernel checks; that does not establish large-leaf feasibility.

## Attribution and scope

Primary source: https://oeis.org/A350417 . This formalizes published candidate values; it does not claim first discovery of those values. Existing canonical critique170089 concerns a registered literal-table statement that does not quantify over packings. The full61-width corrected geometric statement remains the target. No artificial smaller target is being presented as completion of that goal.
