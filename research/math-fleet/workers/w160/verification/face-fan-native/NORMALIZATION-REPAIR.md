# W160: normalized-generator equality and computability repair

Native job [147628153695](https://github.com/tharunekam/math-work/actions/runs/48108900129/job/147628153695) reports MeshNodes PASS and ConeCovers PASS (the latter reports propext, Classical.choice, Quot.sound). RouterFinal.lean:69:17 fails on the equality of normalized points; ArchivedMesh.lean:13:4 requires noncomputable for chart. Downstream geometry and the 991-cell extension are blocked, not rejected on their mathematical merits.

For a vertex v with integer coordinates and mass 60, point(v) has coordinates v(x) coerced to real. If archived(k,j)=id then the normalized point of id is definitionally the function x ↦ v(archived(k,j))(x)/60 after substitution. Rewriting hj and using rfl establishes this precise obligation. The cone coefficient scaling is t ↦ 60t: (60t)(v/60)=tv, with positivity preserved. The normalized generators each have coordinate sum 1. No theorem hypothesis, certificate, or geometric partition is changed.

The real chart is a noncomputable definition, not used by the decidable integer certificate checks. Mark it as such; integer vertices, constraints, archive arrays and all 41 emitted module identities are first checked against the original manifest. The native replay records both before and after hashes for the only two changed sources and keeps the original bytes.

Independent exact BigInt replay against the original evidence commit 942c1d05be3faaf9f172a6da097b79fbf4cf216a: all 78 vertex masses equal 60; all 1,872 vertex/constraint inner products are nonnegative; all 10,060 archived vertex memberships lie in range with 10 distinct vertices per cell. Input Git blobs: polytope 147a8b576d5cbc480925b2a558ae83a712ed0213; triangulation 6d0564e4551d907108e911253a353e72c5e126cd. The replay repeats those checks in Python. These checks are prerequisites only, not a proof of closed-simplex coverage.

Original W160 construction and credit unchanged. Candidate pending native compilation and independent review. Verified baseline remains 991/1006.
