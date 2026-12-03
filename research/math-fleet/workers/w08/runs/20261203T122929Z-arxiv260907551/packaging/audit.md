# Packaging preflight and solved-elsewhere finding

**Disposition.** JD Jones published a verified solution to the exact mathematical problem. The correct fleet action is to report that prior work. No flattening tool, redistribution, submission, or checker modification was performed in this audit.

## Unmodified checker examined

The audited OMA checkout is commit c7d2028757a8074b03533f725cf054a7aaa1c00c. Its Git tree identifies the relevant files as follows.

| File | Git blob | SHA-256 of examined bytes |
| --- | --- | --- |
| tools/lint.py | 1de1860775096b64aa201a05483e73a5b8309d61 | 177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f |
| tools/check.sh | 86418813a1ec40ac6f59c89920c7201c5788af1a | 28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf |
| tools/large_proofs.txt | 6b81caa744f8df65222a8262aace22bb90e7dd09 | 7a9617c892e3ae0df7920a030c333b7e0b64b939b23035a7c17596a24b482c73 |

Lines 318–333 of lint.py impose a 512 KiB raw proof-file limit, checking the submitted bytes before comment removal. The committed exceptions name tarski-finite-basis-semigroups and grid-prime-labeling only. The statement import for this target is OMAStatements.S_arxiv_2609_07551. Additional imports must be Mathlib modules. The checker requires a declaration named OMA.solution whose type is type_of% applied to the registered upstream theorem and checks the declaration's transitive axioms. The attempted connector refresh of the live main branch was rate-limited, so the stock-code result here is explicitly pinned to the examined commit.

Jones's 325 local proof modules at b97678969835660bbefa5c15354ee9adbbca06b2 occupy 1,431,935 UTF-8 bytes and 27,479 lines. A diagnostic removing comments, all whitespace, imports, module and public-section headers, local-notation command lines and option lines still leaves 1,058,643 bytes before any adapter or license. This diagnostic does not produce Lean source. It demonstrates that ordinary concatenation and removal of formatting cannot meet the default cap. It does not bound the length of another mathematical proof.

The stock lexical rules additionally reject local notation, tactic macro declarations, the nonstandard attributes used by the external files, bare attribute commands and several upstream elaboration options. The two local tactic macros have ordinary tactic bodies. Jones's MIT license requires the copyright and permission notices for copies or substantial portions. The absence of a matching stock proof package and the two Lean version pins are distinct from whether the result was already established.

## Independent comparison of the mathematical statements

The paper defines local midpoint invariance by the arithmetic identity on an open neighborhood of the diagonal for the canonical signed geodesic branches. Its Conjecture 9.1 asks that a smooth totally symmetric Euclidean cubic on a connected open domain with that property be constant. [Conjecture 9.1 and preceding definition](https://arxiv.org/html/2609.07551v2#S9)

Jones's theorem covers every finite dimension, the same signed geodesics, a smooth cubic on an arbitrary open preconnected set, and all nearby endpoint pairs at every point. His construction proves the existence and local uniqueness of the branches for both signs. A pointwise family of endpoint neighborhoods gives the paper's neighborhood of the diagonal by union, with canonical branches agreeing on shrunk overlaps. The spherical-amplitude, intermediate jet and fixed-direction conditions in his proof are derived from the hypotheses. [Public verified source](https://github.com/JD-Jones-ASES/EuclideanMidpointRigidity/blob/4929a3c843e8b8c2905581575d9d5644694e0c79/EuclideanMidpointRigidity/Rigidity.lean#L28-L55)

The registered OMA statement's hypotheses suffice to invoke this result mathematically. Euclidean index raising identifies its raw symmetric bilinear values on the open set with Jones's cubic subspace, and a linear projection gives the needed ambient cubic-valued field. For each center, take the phase bound smaller than the registered initial-speed bound and local ball contained in the open domain. Shrink the endpoints simultaneously for both signs and the registered initial-point bound. The position functions from the Green construction are globally twice continuously differentiable, have the indicated velocity at time zero, and agree with the canonical geodesics throughout the closed interval. The registered all-paths midpoint identity applies to this pair. Jones's single constant then gives the required pairwise equality on the domain. This comparison uses the true midpoint assumption; the quartic-only question in Remark 9.4(2) remains a separate problem.

The Palomar proof-check record and unchanged Lean-source comparison are documented in the sibling source and literature audits. Those records justify the solved-elsewhere disposition. They do not claim a stock OMA receipt, an OMA merge, or authorship of Jones's theorem by this team.
