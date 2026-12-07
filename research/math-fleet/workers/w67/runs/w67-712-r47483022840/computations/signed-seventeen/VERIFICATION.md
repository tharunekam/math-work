# Verifying the seventeen-point signed bound

The proof in RESULT.md uses the twelve-point signed ceiling 124. Run the three verification routes from this directory.

    python replay.py
    g++ -std=c++17 -O3 independent.cpp -o independent
    ./independent
    python finite-check.py

The Python replay calculates the deletion constants and diagonal rule, checks the mixed six-point configurations, and verifies the four-cycle contradiction. The C++ program generates all 14,348,907 partially oriented graphs on six labelled points directly. Exactly 139 satisfy the mixed fork signs, and none of them supplies a fork on every light triple. It also uses a separate dynamic program over exact degree and codegree sums.

The finite integer certificate gives a different contradiction using four-point restrictions and the exceptional point. For this calculation the exceptional-pair deficit is at most three. If a regular i has exceptional deficit p≥4, its four regular zero-neighbours k all have exceptional deficit zero because their triple has weight 3−p−Tₖ*≥−1. Two of them, a and b, have q=Tₐᵦ≥1 by triangle-freeness. On the four-cycle i,a,*,b the four triple weights are 2−q,3−q,3−p,3−p. The thirteen-point deletion cap gives ΣT+Σx≥7 on these four points, so p+q≤4, a contradiction.

The certificate counts nonnegative variables for all labelled-pattern isomorphism classes on one to four points. A pattern specifies the regular or exceptional status of each point, the pair deficits, and its signed triple weights. The classes allow at most one exceptional point. A regular pair takes values 0,1,2 and an exceptional pair takes values 0 through 3. On three points, x≥2+Σs−ΣT by the fourteen-point bound, with equality whenever a pair deficit vanishes. Four points must satisfy ΣT+Σx≥5+2Σs and cannot have all four triples ordinary. These conditions generate all 4,021 allowed classes.

The matrix rows use single, double and triple point extensions. First, each fixed pattern extends by as many vertices of either status as remain outside it. Second, for any marked root i the incident deficits on the extensions sum to its total 11+13sᵢ minus the contributions of other points already in the pattern. Third, for any marked unordered pair ij the signed weights of extending triples sum to 9+sᵢ+sⱼ−Tᵢⱼ minus the contributions of other points already in the pattern. Pattern counts at each order sum to the corresponding binomial coefficient. Summing these identities for every occurrence produces the 414 integer equations in finite-check.py. The verifier regenerates all 74,924 nonzero coefficients. An integer combination of the 414 rows using 129 nonzero multipliers has nonnegative coefficient on every one of the 4,021 variables and right side −77,248. The included finite-dual.json bypasses numerical optimization on replay.

The source-pinned Lean receipt lists the immutable input commit, the exact compiler version and command, and its axiom audits. SignedSeventeenCycles.lean checks the pair-deficit diagonal rule, uniform bound on regular pairs, five-point signed inequality, four-neighbour fork contradiction and final degree and cycle calculation. The cycle theorem takes the standard graph incidence identities as hypotheses, and the deletion definitions and path-count identities connecting it to the template are supplied in RESULT.md.
