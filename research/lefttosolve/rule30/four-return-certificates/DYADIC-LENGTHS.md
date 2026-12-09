# Conditional bounds for odd-step progressions of dyadic length

Let m=2^s≥2. In a fixed 2-adic phase cylinder, rescale its coordinates and label its m equally sized subcylinders by j modulo m. Write f_j for the relative occupation of E inside subcylinder j, S for the sum of these m occupations, and α=S/m for the parent occupation. For uniform initial phase X and an independent uniform odd step D, the probability that X,X+D,…,X+(m−1)D all lie in E is at least

**(1/m) Σ_j f_j max(0, S−f_j−(m−2)).**

In particular, if every subcylinder is occupied on positive measure and all odd-step progressions of length m are excluded, then α≤(m−2)/(m−1). Above this threshold there is a unique empty subcylinder up to null sets. Conversely, any subset missing an entire subcylinder excludes all these progressions. At m=4, any parent of occupation above two thirds that excludes four returns at every odd multiple has a missing quarter. This applies at the certified valuations 0 through 13 in the four-section table. The universal total upper bound is three quarters, attained by taking three whole quarter classes. The two-thirds threshold is a sufficient condition for the missing-quarter conclusion.

Fix X in subcylinder j. Among the integers t=1,…,m−1, exactly m/2^(v+1) have 2-adic valuation v. For each such t the distribution of tD is uniform on the shell of valuations v, which contains exactly m/2^(v+1) residue classes modulo m. Thus the sum over all t of the marginal probabilities for X+tD to be in E is precisely S−f_j. The union bound on the m−1 failure events gives the conditional lower bound max(0,S−f_j−(m−2)). Integrate over starting points of E in each subcylinder. If the result is zero and all f_j>0, summing S−f_j≤m−2 over j gives the stated density threshold. Above it the density also exceeds (m−2)/m, so two empty residue classes are impossible. A complete length-m odd-step progression visits every class modulo m.

More quantitatively, if f_j≥η for all j then the progression probability is at least η max(0,(m−1)α−(m−2)). For m=4 this is η max(0,3α−2). The bound refers to averaged phase occupation over odd steps. A finite exclusion for only a single lag has its own scope.

Run `node dyadic-length.js` for full finite checks at lengths two, four and eight for all sets of periods eight and sixteen. [Sharp inverse theorem for length three](ODD-STEP-INVERSE.md)
