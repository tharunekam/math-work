# Support size 31: next exact frontier

Using the same missing-pair, host-composition, and joint fourth-moment certificates as SUPPORT-31.md, extend the histogram screen to n=31. This is separate from any Bose placement search. The new values are M+q=C(31,2)-318-3*31=54, zero class size 81, L=sum max(0,27-9w), G=sum max(0,6w-28), with L+G<=108 and the strengthened lower bounds on M and q as before. A missing pair can still be in at most floor((31-2)/2)=14 positive quadrangles. Replace C(30,4),C(30,2) by C(31,4),C(31,2) in the total fourth-moment inequality. No hyperplane upper bound beyond 108 is assumed.

The independent exact Python replay exited 0. It enumerated 6018 multiplicity histograms with the coarse bound, excluded 4876 by the strengthened analytic bound, 1049 by host composition integer separators (99151 columns), and 41 by exact coupled fourth-moment integer separators. Exactly 52 histograms remain, listed in support31-unresolved-histograms.json. None of those is asserted realizable. The closed n=30 theorem is unaffected. The remaining histograms use only weights 1 through 7 and at most one weight-one direction.

The full local replay package contains the exact executed discovery and verification sources, both JSON coefficient collections, complete stdout/exit codes, and checksums. The larger coefficient collections and verifier for this partial n=31 frontier have not yet been uploaded to this branch; retain the replay archive w102-support31-frontier.zip and publish its exact files before using these exclusions as pinned inputs to hosted searches.

SHA256:
- support31-unresolved-histograms.json 62c8d416ec496f0b01175f163cb5779b8b0d885a9d3b1f18fe6500652e630b0d (remote blob matches executed output).
- support31-host-certificates.json f0f2a54e826aef3b705723a464b407f43ae6bb19f852d654f6a9a53d939dab78
- support31-joint-certificates.json f5ac4243ad2c742c69df334b844ffb2977352f16aff77da0d16e5a48d7aa9f23
- verify-support31-frontier.py d14958c33967ddd1351ce225186647490c8857d0a99529e6801dab25d0557a1a

The support-31 lower-bound theorem (exclusion of sizes through 30) is fully published with exact certificate bytes and two verifiers at 545d3d8f3e39daf0a799575cdb50c2412984692c. This frontier has only one independent exact checker so far. No root result, Lean acceptance, or upstream publication is claimed.
