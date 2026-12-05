# Preserving all covering assignments with at most 2ᵏ sites

Let S be the finite set of sites surviving the already chosen prime rows. Let p₁,…,pₖ be the remaining positive moduli. A residue assignment r selects one residue rᵢ modulo each pᵢ. It covers a site b if rᵢ = b mod pᵢ for at least one index, where rᵢ is represented between 0 and pᵢ−1.

**Theorem.** There exists T ⊆ S with |T| ≤ 2ᵏ such that, for every r, the sites in S are all covered by r if and only if the sites in T are all covered by r. In particular, an infeasible S contains an infeasible subset of at most 2ᵏ sites. The statement permits arbitrary site sets and positive moduli, including repeated moduli if their rows are chosen independently.

**Proof.** To each b attach the polynomial

    F_b(X₁,…,Xₖ) = ∏ᵢ (Xᵢ − (b mod pᵢ)) ∈ ℚ[X₁,…,Xₖ].

The assignment covers b precisely when F_b(r) = 0, because a product of rational numbers vanishes precisely when one of its factors vanishes. Each variable has degree at most one. Thus every F_b belongs to the vector space over ℚ with basis the squarefree monomials ∏_{i∈J} Xᵢ, where J ranges over the 2ᵏ subsets of the indices. Select a basis from the finite family of coefficient vectors of F_b, choosing one original site for each selected vector, and call the resulting set T. Its size equals the rank of the family, which is at most 2ᵏ. Evaluation at a fixed r is a linear functional. If all selected polynomials vanish there, every F_b does. Conversely all selected sites belong to S. This holds simultaneously for every residue assignment. ∎

**Sharpness even among subwindows of a primorial period.** Choose k distinct primes, and use residues 0 and 1 for each. For each w ∈ {0,1}ᵏ, the Chinese remainder theorem supplies a site b_w ∈ [1,∏pᵢ] with residue pattern w. Take S to be the 2ᵏ selected sites. For any given w choose rᵢ = 1−wᵢ. This assignment leaves b_w uncovered and covers every other site: any other word differs from w in some coordinate and hence equals r there. Every proper subset therefore loses at least one distinguishing assignment. In fact S is infeasible, since for any r one can choose a binary w differing from r in each coordinate; erasing any one site makes it feasible. This proves worst-case sharpness. The construction uses a subset of a period. It does not claim that every such S arises as the survivors of the preceding prime sieve.

**Use in the Erdős 687 search.** The reduction applies anew within each fixed profile for the earlier primes. With two moduli, at most four sites determine all covers. With three, at most eight do. The computed rank can lower these caps further. Working inside one short interval or restricting how the earlier sieve produces S might yield stronger bounds. The ambient 2ᵏ bound alone gives no estimate uniform in x for Y(x).

**Exact replay.** The program builds coefficient rows by multiplying one variable factor at a time. Integer elimination multiplies a row by a nonzero pivot before subtracting a multiple of an earlier row. Dividing by the greatest common divisor of its coefficients preserves its span over ℚ. It keeps an original site exactly when its reduced row is nonzero. The controls compare all covering assignments before and after compression, enumerate candidate subsets on small configurations and reconstruct the sharpness examples at actual CRT sites.
