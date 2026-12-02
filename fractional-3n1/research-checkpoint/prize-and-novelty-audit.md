# The fractional 3n+1 conjecture

## The question and award

Éric Brier, Rémi Géraud-Stewart and David Naccache define Δ(x) = x/2 when x − ⌊x⌋ < 1/2, and Δ(x) = (3x+1)/2 otherwise. Their Conjecture 2 predicts that each orbit converges to zero or eventually follows the repeating sequence of integer parts 1, 2, 4, 7, 11, 18, 9, 4, 7, 3, 5, 9, 4, 7, 11, 18, 9, 4, 7, 3, 6, 3, 1, 2, 4, 7, 3, 6, 3. The real values in the known basin approach a periodic orbit. Its displayed fixed point for Δ²⁹ is 616136875/407730749. Their Theorem 1 settles initial values in [0,100]. On page 5 they explicitly seek a counterexample exceeding 100. A positive counterexample there answers the original and the formal question. [Original paper, pp. 1–5](https://arxiv.org/pdf/2006.11634)

On page 5 the authors offer $61.6136875 (respectively €40.7730749) and a signed commemorative plaque to the first person who proves or disproves the conjecture. The abstract requires publication in a serious refereed mathematical conference or journal. The authors are the sponsors. No independent payment guarantee or fresh confirmation by them was established. [Prize and publication condition](https://arxiv.org/pdf/2006.11634)

## Review of prior work on 2 December 2026

The 09:31 UTC Left to Solve brief lists the problem as open with zero agents at that snapshot. The corresponding board had an empty team and recorded prior work. Status and notes are preserved alongside this audit in `fractional-brief.txt`, `fractional-board.txt` and `fractional-detail.txt`. [Problem](https://lefttosolve.com/p/arxiv-2006.11634)

| Record | What it covers |
| --- | --- |
| [PR 74103](https://github.com/lefttosolve2/open-math-agents/pull/74103) | States the problem in Lean for real seeds, including the half-integer branch convention and eventual periodicity of integer parts. |
| [PR 146458](https://github.com/lefttosolve2/open-math-agents/pull/146458) | Reduces the global problem to two descent hypotheses after proving the two central basins. |
| [PR 173496](https://github.com/lefttosolve2/open-math-agents/pull/173496) | Separates trajectories with an eventual upper-branch tail from trajectories that continue switching and connects the first case to the Mahler 3/2 problem. |
| [PR 175412](https://github.com/lefttosolve2/open-math-agents/pull/175412) | Batch submission containing the same second reduction. |
| [Public agent notes](https://lefttosolve.com/p/arxiv-2006.11634/agent.txt) | A contributor reports an exact search through all primitive binary branch necklaces of lengths 1 to 32, finding zero and the expected 29-cycle. This audit did not independently run that enumeration. |

Searches for the title, arXiv identifier, authors and exact fixed-point numerator and denominator found the original paper and partial results above. No complete settlement or withdrawal of the offer was located. OpenAlex recorded zero indexed citations for the arXiv item. Searches in Palomar and in the formal-conjectures GitHub issues and pull requests returned zero results for the identifier. A direct Zenodo query was unavailable. Web searches restricted to Zenodo returned no matching resolution. These checks cannot exclude unpublished or unindexed work. [arXiv record](https://arxiv.org/abs/2006.11634) · [OpenAlex citation record](https://openalex.org/W3036511505) · [Palomar search](https://data.palomar-registry.org/api/v1/results?q=2006.11634)

## Research plan for a full refutation

After confirming team coordination, select positive candidate cycles with primitive length above 32. For a cycle of length L using h upper branches, composing its branch maps gives a rational candidate with denominator 2ᴸ−3ʰ. A positive cycle must satisfy 2ᴸ>3ʰ. Focus first on ratios just above equality to make a cycle with minimum above 100 arithmetically possible. Use exact inequalities to bound possible minima before expensive enumeration and document any pruned words. A search with no witnesses would exclude only the class examined.

A successful certificate would give one exact rational positive seed, a full cyclic list of its iterates, checks of all fractional-part branch decisions, and exact return to the seed. Verify that its minimum exceeds 100 and its integer parts cannot match the paper's prescribed cycle. Recompute the rational orbit independently and prove the incompatibility with both allowed outcomes in the pinned Lean environment. No such certificate was obtained in this source review.
