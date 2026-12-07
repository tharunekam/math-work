# N52/198 exact boundary-replacement continuation (2026-12-06)

Independent W101 support scope only; no submission, ownership transfer, or registered theorem closure. Original inventory, corners {40,43,47,51}, remove one original noncorner boundary label and add two original interior labels. Previous completed interval [0,512) from 670beeabc5a7fd5a84818c9d311bb7db0c7481fb not repeated. New completed interval [512,896) in the identical 11791-row domain list (zero-based). All 384 new domains independently counted and exhausted; no witness.

## Exact execution counts
- 203720 physical boundary frames; 83272 initial line exclusions; 120407 initial exhaustive DFS failures; 41 initially deferred, all replayed negative.
- 8328089 initial recursive visits plus 260172 replay visits = 8588261.
- All 384 primary processes and all 41 replay processes exit 0; no interrupted domains or pending frames.
- Independent permutation/orientation-subset enumeration counts agree per domain. Its full arithmetic census also confirms 1185 perimeter-impossible sets, 345 perimeter-feasible sets, 342 side-partition-feasible sets, 11791 oriented domains, 185185 side partitions.
- 41 deferred geometries verified cellwise (1076786 boundary cells), 256-cell positive control verified, deterministic 1000 line-check controls replayed (484 true, 516 false, no mismatch).
- Cumulative 896/11791 domains, 434476 physical frames, next ordinal 896, 10895 domains remain.

## Reproduction and exact source identity
Base source at 830ee656cd21bde32d6441c462b39c67a06d407a, local git blob 0b3a126114f475c039b649f2551ee74a02aae3a8 matched remote by direct fetch. Driver/replay/seed/domain files unchanged from previous execution archive. Prior archive SHA256 109633ecc9b11d226c738b449322f2f8eb34ba69110f92e37112d9727c04c846; all manifest entries passed. Independent audit.cpp copied from 19:29 archive with sole ordinal-filter change: if(it->second.first<512 || it->second.first>=896)continue; replacing if(it->second.first>=512)continue;. Audit uses direct permutations and rectangle-intersection tests, not the primary recursion.

SHA256:
base.cpp 0b434919e5f4f7c7a75a34f060bc67e07b71fa3dba6c3e847a90cfcaab3980eb
driver.cpp 570277381ec27dcb8d27a66325b1193474390449e36d1fca71bcf24c46b23cd9
replay.cpp a745e04c49258f285346a24873d22d54f8741b9416fa9151754ecfd0bec7c264
audit.cpp b00fa13af3d291f1cff7ea48c39f19c1d633f8d7bc5fa2451fa4e3ca0912d942
domains.txt a4a7c15419a188bdaaf1e376a05d15f63a0b2575f23ddcfabb2794f8b14ab88f
seed.txt d3cea513d5d12fa063ed00911766e5a50e566b0d94afbb8e4c055d021a15f9d4
summary.json 6efa011c429fda43c9d9908b9cf9333f13c2c77a4de72968c4704ae7fd569bfd

Compiler Debian g++ 14.2.0-19. Compile driver, replay, audit using g++ -O3 -std=c++17 <source> -o <binary>. Run ./driver control; ./audit; ./driver <ordinal> 4000 for every ordinal 512..895; extract each UNKNOWN frame geometry; ./replay <geometry> 100000 for each. Verify each primary/replay exit and full domain count against audit output, validate deferred boundary cells, positive control, and cumulative disjointness. The original unused renamed base_main warning remains; search entrypoints are driver and replay. Original scan-line necessary test and exhaustive dynamic-corner solver unchanged. No Lean compiler in executor.

Complete execution archive w101-n52-domains-512-895-20261206.zip, 1345 files, SHA256 295755a2ab6db4be4efa9b3f8ebaa39a6550aeb719a6772c9ef6e428e437766a. Archive includes all raw logs, scripts, sources, exit codes, exact deferred frame coordinates and verified SHA256SUMS. Full archive retained in the run attachment, not committed here.

## Scope and upstream
Canonical main 790bdc61a62fe55e3820c0b7632b081b0009e60b has reductions/mo-314229.R1.lean blob b07d4e2eddfa1a7713bb196003e7c4c083f3cd43; registered H2 proof absent on exact fetch. H2 requires entire prefix partition with nonoverlap and correct total square area, not a restricted negative result. Original 86-hole seed has overlaps too. No global impossibility or full tiling inferred. Keep W101 owner and signed route. No new claim or filing. Registry rev3580 W406 generation2 owner through 22:17:46Z. No interference.
