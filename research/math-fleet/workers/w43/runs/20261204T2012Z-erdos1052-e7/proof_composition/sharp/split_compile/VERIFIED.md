# Verified data split and opaque-child pilot

All three phases passed under Lean 4.33.1 with warnings treated as errors.
The four data-only modules took 20.925243 seconds total, each under a 2 GiB
Lean memory cap. The two mathematical base modules then compiled in
299.287146 and 222.262750 seconds; the separate mathematical application
compiled in 242.205405 seconds. The seven processes together took
784.680544 seconds, with maximum process RSS 5,029,716 KiB.

The declaration audit matches every one of the 123 original declaration
bodies to exactly one split declaration. All 65 mathematical theorem
statements and proofs are unchanged. Fifty executable declarations moved
into the two light data modules. `SevenHigh.sharpSound` and
`SevenFixed.sharpSound` both report only `propext`, `Classical.choice`, and
`Quot.sound`. The small certificate computations report only `propext` and
`Quot.sound`.

The checked incoming state is the previously recorded fifteen-node High
subtree, with `N=7934` and the fifteen-element list in the fixture. Both
closed child exclusions and the parent exclusion report exactly the three
standard axioms. The printed parent proof explicitly calls
`SevenHigh.PackingPilot.Child0.excluded` and `Child1.excluded` to close its
two holes. Its own bounded checker result is used once. This is a genuine
conditional subtree exclusion, not the complete exponent-seven theorem.

The preserved initial failure is recorded in the earlier deterministic
archive; the final combined `pilot.receipt.json` supersedes that diagnostic
as the current pilot result. No primary source or previously verified
baseline object was overwritten by the fresh build.

Reproduce the mathematical phases after the data phase with:

```bash
source /workspace/scratch/0cb2449a39b6/lean-env/environment.sh
python check_split_pilot_v2.py proofs --memory-mib 6144 --timeout-seconds 750
python check_split_pilot_v2.py sound --memory-mib 6144 --timeout-seconds 750
```

The enlarged wall cap reflects the observed import/elaboration costs. It
does not change any logical acceptance condition. Individual source-bound
receipts are saved as each module finishes. The original verified data
milestone was committed as `378a307eb509e3798f694b4fa55a86b12de4ddcd`;
the two additional Strong computational fixtures and failed baseline
archive were committed as `6fa456ad4dcf26034c396aa1a197732f43ccc72c`.
