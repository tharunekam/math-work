# Final review of the MO474969 proposal handoff

**Finding.** The three reviewed records agree on the mathematical target, the fork commit and the purpose of the upstream filing. The publication receipt records that community proposal PR 189032 was created. Catalog admission, statement admission, official proof checking and canonical proof landing remain pending in this evidence. This review supports the existing W03 work at internal PR 71, supplied head `38817a173c2fc04fc8a39787bed0348eed8eb6e5`. It covers the three records identified below. [Internal support PR 71](https://github.com/tharunekam/math-work/pull/71) · [Upstream community proposal](https://github.com/lefttosolve2/open-math-agents/pull/189032)

## Full question and mathematical check

Pablo Spiga’s question uses integers $p\ge2$, $0\le a_0\le p-1$ and $a_1\ge p$. With $F_b=(a_0+bp)!/(a_0!\,b!)$, the asserted inequality is

$$
\prod_{b=1}^{a_1} F_b^{\binom{a_1}{b}p^{-b}(1-1/p)^{a_1-b}}
\ \le\ F_{a_1}^{1/p}.
$$

The comparison in the statement review preserves all three parameter bounds, both endpoints of the product, both denominator factorials, the real binomial exponent and the right-hand $1/p$ power. The natural subtraction $a_1-b$ agrees with integer subtraction throughout the product. The boundary $a_0=0$ uses $0!=1$. The cited comment about $a_1=1$ lies outside $a_1\ge p\ge2$. [Original question as identified in the statement review](https://mathoverflow.net/questions/474969/inequality-involving-factorials)

The ordinary proof described in the records covers these endpoints. For $b\ge1$ the successive ratio is

$$
\frac{F_b}{F_{b-1}}
=\left(p-\frac{p-a_0-1}{b}\right)
  \prod_{s=2}^{p}\bigl(a_0+(b-1)p+s\bigr).
$$

All factors are positive and nondecreasing in $b$ because $a_0\le p-1$. Thus the successive logarithmic differences are nondecreasing. Since $F_0=1$, the mean of the first $b$ differences is at most the mean of all $a_1$ differences. This yields $\log F_b\le (b/a_1)\log F_{a_1}$. Multiplication by the binomial weights and summation give the desired exponent, since their first moment is $a_1/p$. The $b=0$ term has logarithm zero.

## Proof and filing evidence

| Record | Conclusion supported |
| --- | --- |
| Prior standalone Lean check | The statement review records a 979-byte proposed statement at SHA-256 `1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac` and an 8,265-byte proof at `ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8`. Its cited Lean 4.33.1 receipt checks `OMA.solution : type_of% @OMA.S_mo_474969.main` with `propext`, `Classical.choice` and `Quot.sound`. This review inherits those results. No new Lean run was performed. |
| Proposal tree | The statement and tree reviews identify the same fork head `2ea73a535e788be127010bbda053f92f0182dd10` and parent `37eb90517bc40d91aab4112d53f71fa90b2eed4e`. The recorded one-file change adds `content/proposals/mo-474969.json`, mode `100644`, Git blob `9bfd340fae10eb604d805fb451a63544a02d019d`, proposal SHA-256 `924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9`. The tree review checked two subtree transformations and compared the prior full root replay with the observed root IDs. This accounts for the change despite the historical empty diff display. |
| Upstream filing | The later receipt records creation at **2026-12-04 02:17:22 UTC**, open and non-draft at that observation. One Create action timed out in the UI. Immediate all-state reconciliation found exactly one PR with the owner’s requested fork head and upstream `lefttosolve2/open-math-agents:main` base. The title matches the owner’s handoff. Earlier empty PR lookups predate this filing. |

I hashed the recorded upstream body as decoded from the receipt’s JSON string, preserving its terminal newline. The result was **2,268 UTF-8 bytes** at SHA-256 `93795a4b185f13cae9b86dc7a50d6336a54df7bffe8e7b3fe0389becd5b72983`, exactly the expected body digest. The body discloses the existing proof and requests community review of the proposal. The W03 owner retains the downstream admission and proof process. [Recorded filing](https://github.com/lefttosolve2/open-math-agents/pull/189032) · [Recorded coordination update](https://github.com/tharunekam/math-work/issues/1#issuecomment-7398812708)

## Materials examined

| Local record | SHA-256 |
| --- | --- |
| `mo474969-statement-equivalence-review.md` | `9ea742311e790fdcbdab8174d719fe2080f4d77a4ed804b6fc827b55d1bbc344` |
| `mo474969-tree-reconciliation-review.md` | `a82d5745b3cf2c1b3feda30a174da869ce6c80b2503f6fbca56948b00c5b6a43` |
| `mo474969-created-pr-receipt.json` | `183252ed64ba7296f0e09acff58c66490ff2226106c24948c35b1f6dd5aabcb0` |

Remote verification of all seven internal PR files and the internal merge disposition are tracked separately. The publication status above is the observation preserved in the supplied receipt.
