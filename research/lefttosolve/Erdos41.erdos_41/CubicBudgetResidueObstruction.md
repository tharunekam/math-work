# A residue obstruction at every cubic budget

Let a finite ordinary B₃ set have m distinct integer sites in an interval of diameter R. Choose any finite list of moduli qⱼ≥2, and let sⱼ be a positive upper bound for its occupied residues, with sⱼ≤qⱼ. Define

    M = lcm(q₁,…,qᵣ),     F = ∏[(sⱼ−1)²+qⱼ−1],
    C = (∏sⱼ)² ∏(qⱼ−1).

If m≥10M and R≤D m³, then M F ≤ (8D+1)C. In particular every finite subrow has a bounded residue loss at its own cubic price. Overlapping prime factors are allowed. When the qⱼ are pairwise coprime, M F/C is exactly ∏[1+(qⱼ/sⱼ−1)²/(qⱼ−1)].

The mixed-radix difference histogram h counts all m² ordered pairs. Its second moment counts quadruples (a,b,c,e) with M dividing a+b−c−e. For each fixed offset there are at most 2m quadruples whose two sides are disjoint as multisets of sites: fixing one signed coordinate leaves an ordinary B₃ cancellation with at most two orders. The union of quadruples with a shared site across the two sides has size at most 4m³ over every offset combined. If 2R≤LM, there are at most 2L+1 attainable offsets divisible by M. Applying the positive product test to the same histogram gives

    m⁴ F ≤ C[(2L+1)2m + 4m³].

Take L=⌊2R/M⌋+1, multiply by M and apply R≤D m³. The main term is at most 8D m⁴. The remaining 6mM+4m³M is at most m⁴ for m≥10M. Each statement, including the true modular-divisibility step for a noncoprime family, was checked in the pinned Lean kernel.

For an infinite or finite set A, suppose that for each D there is a finite palette family valid on all its sites with M F>(8D+1)C. Then every subrow of A with m points in [0,N] satisfies D m³<N as soon as N≥D(10M)³+1. Indeed m≥10M would contradict the preceding bound if N≤D m³. The smaller values of m satisfy the inequality directly. Applied to A∩[1,N], this forces the original normalized counting function to tend to zero. The pure-core endpoint is `PaletteZeroDensity.eventually_below`. `PaletteObstructionUpstream.lean` expresses `counts` and `zero` in the original `NtupleCondition` and `Set.ncard` vocabulary; its checker is tracked separately.

The additional hypothesis concerns arbitrarily strong losses across occupied residue classes. The unconditional Erdős 41 problem still requires an argument for rows that can occupy all residues at every fixed modulus. The seven-module product test and its squared test norm appear in `PaletteKernelSieve.md`, and `HereditaryResidueSieve.md` applies the inequality to polynomial images such as the cubes.
