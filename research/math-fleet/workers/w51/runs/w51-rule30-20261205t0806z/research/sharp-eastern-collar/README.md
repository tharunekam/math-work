# Alternating Rule 30 columns with a sharp eastern collar

Fix a whole-line configuration and observe the column at 0 from time 0. Suppose positions 1 through 22 are initially white except for a single black cell at 6. The candidate theorem `alternating_iff` states that its first N observations equal 0, 1, 0, 1, … exactly when the N initial cells at positions −j, for 0 ≤ j < N, are black precisely at j ≡ 1 modulo 7. The configuration at every position outside the stated conditions is unrestricted.

If every position −j with j ≥ B is white, a discrepancy must occur by time B + 6. This translates to any starting time and any observed column. The additive constant is attained at each B = 7n + 2 by taking black cells at 6 and at −(7k + 1) for 0 ≤ k ≤ n. The other sites are white. The first discrepancy is exactly at time 7n + 8.

The right length 22 is necessary for this characterization with this fixed prefix. The finite configuration supported on −57, −50, −43, −36, −29, −22, −15, −8, −1, 6, 22 matches the required pattern on the first 21 eastern cells and all 64 western cells with j < 64. Its center first differs from the proposed alternating sequence at time 63. Both a finite-cone computation in Lean and a separate scalar implementation check this witness.

## Which eastern cells suffice?

Of all 4,194,304 subsets of the 22 eastern positions, exactly ten prescriptions retain the prefix equivalence for every whole-line configuration and every N. They are exactly the supersets of two inclusion-minimal prescriptions. One leaves positions 8 and 10 free. The other leaves positions 10, 16 and 20 free. The sites a prescription fixes must have the values specified in the opening paragraph. The remaining eastern cells can have either value.

The candidate theorem `W51.CollarMinimality.classification` quantifies over arbitrary prescriptions. Its necessity proof uses 20 actual finite whole-line configurations. Eighteen disprove omission of each individually required site. Two more disprove simultaneous omissions {8,16} and {8,20}. The ground proof computes the center bit at the failing time in its exact triangle. The separate scalar audit checks every earlier time too.

## Certificate

A forced alternating left boundary drives a 26-cell strip with either exterior input bit allowed on every tick. The fully fixed pattern has 16 completions and a 5,898-state closure. Allowing all ten admissible low patterns gives 160 initial strip states and a 7,614-state union closure. At even times, the first strip bit is black exactly at phase two. All 15,228 edges of the union are checked cell by cell. The checked property suffices to glue the driven right half to a four-phase ether on the left. Left permutivity then identifies the first mismatching western position with the first mismatching center time.

`node audit.mjs finite.json` reconstructs all states, verifies the 306,696 local bit updates and replays the physical counterexample. `node classification.mjs classification.json` rebuilds both minimal sufficient closures and their union, checks all 395,928 scalar cell updates of the union, replays every physical witness, and enumerates all choices of prescribed sites. `node emit.mjs` checks all 17 generated Lean files against the union. Its packed 54-bit records have seven-byte little-endian SHA-256 `e5c9ef25a7e56fd5d6f375bedec03c216f43e9cfb626f6fdac53b790893ef059`.

`python verify.py` checks the exact manifest blobs with the official Lean 4.33.1 Windows release. On a machine with the matching installed release, `python verify.py /absolute/path/to/lean` uses that compiler. The source manifest records the expected exports. Each compiler invocation records original stdout, stderr, exit status, and object digest. The current packet has passed the independent numerical audits. Its formal verdict is pending the original compiler run.

## Attribution and scope

The period-seven, four-tick ether is a spatial translation of the sponsor's `Rule30Ether.etherTable` in WolframInstitute/Rule30PrizeKit at `86e18fa1a764f0b208cb6de174422dfcc345dfdd`. The related sponsor modules include `Rule30PeriodTwoSingleCell`, `Rule30EtherEdgeZero` (including `entry_2_0`), `Rule30ZeroBoundaryBarriers` (including `c7cut`), `Rule30TruncatedEtherFront`, and `Rule30MassCounterexamples`. The finite collar characterization concerns a specified initial eastern pattern and the explicitly phased alternating trace. The listed nonperiodicity theorem for Rule 30 from the singleton seed remains open on this worker.
