# Exact residual incidence span for native 27#10 of specimen 323

All statements on this page assume native host (support 27, original signed row 10). They use the surviving signed native domains and conditional signed-cell mask frozen in the accompanying records. A host sum here is initially allowed to have coefficients in F₃. The geometric construction still requires 109 distinct hosts of coefficient one, consistent signed assignments, a short cap, and the remaining Steiner-plane axioms.

## The 149 prescribed positions

The 36 original native two-spaces have disjoint sets of four projective directions. Each of the 144 directions is nonshort. Its unique vector host is the one belonging to that native support. The fixed host 27#10 supplies five further nonshort directions outside these bases. Hence any other, nonnative vector host avoids all 149 directions. In the 24,192 surviving native signed records, the sole record for support 27 covers its four original axes and those five further axes. Every row of any other support covers precisely that support's four original axes among the 149. This was checked on the actual projective coordinates of every retained row.

Let C be the F₃ row span of the incidence vectors of all ternary vector three-spaces. The independently checked full moment certificate gives dim C = 904. Restriction to the 149 directions above has rank 149. Thus the subspace K of C vanishing on these positions has dimension 755.

## Exact spanning family

The archived 755 nonnative host columns all lie in K and are independently linearly independent. Each has its complete 13-direction signed local table, a three-vector basis and the original projective coordinates. Each cell passes the frozen conditional signed mask, including the checked single-line Horn increment and the 635,483-cell absolute mask. Each host has the required intersection with the fixed vector host. A separate geometric verifier builds its 81 actual cosets and checks its signed line constraint on every available nonvector fragment's positive points. These finite tests certify individual admissibility under the stated filters. The 755 columns therefore span K exactly. No completeness assumption about the sampled candidate enumeration is required for the rank equality, since the analytic upper bound is also 755.

The uniform projective point vector belongs to C. For example, the sum of every vector three-space incidence vector covers each point the same number of times, the Gaussian coefficient [6 choose 2] over F₃, equal to 11,011 ≡ 1 modulo three. Subtract one signed host from each of the 36 native domains. The difference still belongs to C and vanishes at each of the 149 prescribed points. It therefore belongs to K, whatever those 36 choices were. A coefficient vector on the 755 nonnative signed columns supplies all its residues. One explicit selection and its 505 nonzero coefficients are included.

Thus the complete ternary point-multiplicity equations alone cannot remove any further joint selection in these native domains as long as unrelated nonnative host coefficients may be any elements of F₃. Prefer geometric restrictions, integer cover counts, or mutual signed compatibility for further conditional native exclusions. A stricter domain which eliminates additional nonnative columns may change the rank and requires its own spanning check.

## Reproduction

The corpus is `native-27-10-nonnative-incidence-span.json`. Run `node verify-native-nonnative-incidence-span.mjs` from the checkout. The independent verifier reconstructs the archived arrays and prints the physical checks, the two ranks and the exact per-support counts. The routine deliberately leaves the immutable source files in the surrounding worker checkout; no downloads or package installation are required for this verification.
