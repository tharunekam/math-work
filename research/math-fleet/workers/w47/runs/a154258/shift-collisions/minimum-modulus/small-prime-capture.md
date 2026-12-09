# Complete small-prime capture source

The source theorem TenFactorSmallPrimes.captured covers every prime strictly between two and 3000. For every residue whose class in the 255-value sample has more than two indices, it returns an original permitted profile with that exact mask and with positive label equal to the prime.

The prime-three proof reuses TenFactorSmallPrimePilot. The 26 numbered capture modules handle the other 428 primes, from five through 2999. They use every one of the 3739 remaining positive profiles. The full family therefore accounts for all 3742 original positive profiles.

## Finite residue partitions

FiniteResiduePartitions proves that a finite residue-indexed partition equals the actual residue classes whenever its parts cover the sample, stay inside it and have their recorded residues. A second theorem transfers any large-part profile witness to every large residue class.

Each concrete prime module supplies the partition and checks those properties by kernel reduction. Large parts refer directly to the existing TenFactorData masks. Parts of size one or two are stored as explicit indices. The source contains 84459 nonempty parts across the 428 primes, with 109140 indexed residue checks.

The array encoding uses zero for an empty part. Codes below 4096 refer to the original profile at index one less than the code. A free part has code
$4096+(i+1)+256(j+1)$ for two indices, or $4096+(i+1)$ for one index. All point indices lie between zero and 254. The finite partition checks establish the meaning of every decoded part.

The final module checks the complete bounded prime list and joins the 26 group theorems with the original prime-three result. The source family contains 887 named theorem audits and zero placeholders. Native elaboration is pending.

## Independent source replay

Running node check-small-prime-capture.cjs reads the actual Lean arrays, independently sieves the prime list, reconstructs every residue class using exact integers and verifies every decoded part. It also checks that all 5148 masks and labels in the original Lean profile table match their archived JSON records.

The saved replay covers 593818 encoded residue slots, 80720 free parts and all 3739 new positive-profile references. All 29 source hashes and the original profile-table hash are recorded in small-prime-capture-replay.json.

The nine-module 299-audit anchor-zero pilot continues on its source-pinned native run. Its results will guide the full capture build.
