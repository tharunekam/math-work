# Exact integer proof of the product sieve's lower bound

For any list of sampled sites and any finite list of cyclic coordinates, let coordinate j occupy at most sⱼ specified residue classes out of qⱼ, with 1≤sⱼ≤qⱼ. No independence or coprimality is needed for this lower bound. Order the coordinates and encode the actual componentwise cyclic difference of two sites as a mixed-radix integer. If h(z) counts the ordered site pairs having code z and m is the sample size including repetitions, then

    m⁴ ∏ⱼ [(sⱼ−1)²+qⱼ−1] ≤
      (∏ⱼ sⱼ)² ∏ⱼ(qⱼ−1) · Σ_z h(z)².

The seven pure-core modules ending in **HereditaryPaletteEnergy.lower_energy** prove the displayed integer inequality for arbitrary samples and arbitrary finite coordinates. Each occupied palette supplies a tag in Fin sⱼ whose equality is exactly equality of the original residues. The residues themselves take their actual values in Fin qⱼ. The theorem computes cyclic subtraction, the mixed-radix encoding, the actual pair histogram and all factors. Together with the physical upper bound in HereditaryResidueSieve.md this gives the stated residue obstruction for every cubic budget.

Write a=s−1 and b=q−s. Give a coordinate difference weight a+b when it vanishes and a otherwise. Its value is a+b·1_{difference=0}. For any set J of coordinates, the number of site pairs agreeing on all coordinates in J is at least m²/∏_{j∈J}sⱼ. Their joint tag has at most ∏sⱼ possible values, so this is finite Cauchy–Schwarz on its actual histogram. No independence is needed.

Multiply the positive coordinate test weights and sum over all ordered pairs. The mass after multiplication by ∏sⱼ is at least m²∏[sⱼaⱼ+bⱼ]. This follows by expanding the product into nonnegative terms, or by recursively imposing each zero condition and applying the joint collision bound. The complete residue-table sum of squares factors into ∏[(a+b)²+(a+b)a²] = ∏[(q−1)(s a+b)]. A second integer Cauchy–Schwarz, now on the difference histogram, proves the theorem after cancellation. In the q=1 degenerate case both sides are zero when present; the kernel handles that case as well.

The receipt records seven warning-fatal native kernel invocations, source and object checksums, and their axiom audits. The physical B₃ inequality on the fourth moment at a coprime product is proved separately in HereditaryResidueSieve.md; the seven modules here certify the full tensor lower bound for sampled cyclic residues.
