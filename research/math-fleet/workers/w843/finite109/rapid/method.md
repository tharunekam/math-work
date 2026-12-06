# Integer upper-bound certificates for 312 consecutive sites

For each remaining prime, a covering choice selects one residue. Its contribution to the weight covered is at most the heaviest residue class. Consequently, a positive integer weight assignment whose mass exceeds the sum of those maxima precludes a cover. A failed search branches over **every** residue of the next prime. Floating-point subgradients only propose integer weights. The independent replay recomputes the weight and every residue-class capacity using BigInt.

Run `node rapid/generate-profile.mjs 109 312 1 1 > profile.json` in this directory to reproduce the normalized (0,1,1) branch. The generator starts from unit weights and averages the gradients from tied maximizing residue classes. After at most 448 iterations it either emits a verified integer witness or splits. No feasibility or infeasibility conclusion follows from a floating-point tolerance.

A profile receipt covers a single pair of residues modulo 3 and 5, after fixing the even class modulo 2. The archived whole-cutoff checker assembles the eight reflection representatives into fifteen profiles and verifies the 311 interior sites and both unit endpoints independently. The finite cutoff is a component of the Jacobsthal research problem. A machine-integer replay and an ordinary Lean kernel receipt are recorded separately.
