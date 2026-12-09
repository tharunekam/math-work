# Compact tube lemma for exact detector avoidance

Status: staged Lean candidate, native verdict absent. Base b28d63cf338d776ca5ce493288e053d476a307fe.

The previous detector-prefix argument needed a stable first-row choice. Rather than formalize the norm bound and minimum of a finite maximum, use the compact tube lemma directly.

For a compact normalized cone K = sphere(0,1) ∩ zeroLocus(S), define the open subset O of coefficient tuples times homogeneous vectors by the condition that at least one row has nonzero evaluation. Each row evaluation is a finite sum of products of continuous coordinate projections, so O is a union of open nonvanishing loci. The map projPt sends K onto X by W863ProjectiveCompact.unit_image. Every nonzero representative of a point of X is a nonzero scalar multiple of some representative in K; evaluation scales by the same scalar. Thus avoiding K is equivalent to the registered Avoids predicate, not just a sufficient test.

If (u,z) belongs to O for every z in K, the compact tube lemma gives a parameter neighborhood V of u and a neighborhood W of K with V × W contained in O. Therefore all v in V avoid K. This proof works for empty K too, and requires no norm constants or finite maximum. The pinned Mathlib lemma IsCompact.mem_prod_nhdsSet_of_forall provides the tube in filter form; Filter.mem_prod_iff extracts the rectangle and subset_of_mem_nhdsSet covers K.

Fix an avoiding tuple u, and let f(c) replace precisely row zero by c. Coordinatewise f is continuous, and f(original row zero) = u. Its inverse image of the open avoiding set is open and nonempty. Any dense constraint G on c meets that inverse image, by Dense.exists_mem_open. The old tail is untouched; W863DetectorCut.smallSupport_section_of_avoids now gives the exact registered bound on the chosen section. In particular once density of regular rows is formalized, one can select a regular section with fixed tail; one may also use the dense Gaussian-rational grid if the regular set is open dense (intersection with the open regular set is then handled separately). No claim that regularity density itself has been natively proved.

The new candidate has five named theorem declarations, all unverified. It is independent of new quantitative coefficient estimates. It is kept outside active checker inputs. The proof does not realize divisors, establish the period comparison, solve the singular support lifting step, or verify H2.

Source bindings: W863DetectorCut b41d0eb6787b2df1a228f6fd42bcdccd612d41c7; W863Avoidance c29b72bdfefe1d90bab402fbc5d622a6e391a075; W863ProjectiveCompact 35f1847ba24dbe1257bc19cf60157ddad3a7d1f7. Mathlib 0df444a360eaa60ab8c11dca51a86af692955474: Compact.lean aa698bfb12cd1fc31cbeb7efe61a8ed32b98a220, Prod.lean 9ba0b26e290fe850ba43a785d59881ff873a8936, NhdsSet.lean 6baf56c2ff568330e26dbca1cbfaa5ea647500e4, Closure.lean a69a307267e848f22ccfaa635da7458ef512f9db. Exact signatures inspected; no compiler run.

Native observations: stock 48192546008 queued (job 147923849347), research 48192545989 queued (new assigned job 148034420005, no compiler output), projective 48192546142 queued (147923849250), W390 census 48209845365 queued (147982965603). Original Windows rejection and Stokes errors re-read from native logs. Original Linux and H1 scheme jobs cancelled. No additional distinct accepted theorem.
