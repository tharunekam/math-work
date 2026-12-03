# Qualification of the earlier literature-status inference

**Correction.** The general sign assertion has not been established by this work. The primary text retrieved in this bounded review does **not** decisively determine whether the lower bound for every index at least two was already proved in Möller’s original article. The earlier note must not be read as establishing historical or global openness of that component.

The original report version, SHA256 `7c9307f018f56ecd959955d5de0a44458d3411cea9e522d967f8490f0f16e1b0`, is preserved in [published Git history](https://github.com/tharunekam/open-math-agents/commit/a667ae3e). The [latest report](TRIAGE_LITERATURE_STATUS_REVIEW.md) now carries a conspicuous correction and qualified first finding. This supersedes the stronger historical inference, not the correctly identified alternating-neighbor counterexample.

## What needs qualification

An open question of the form $0\le e_k\le1/2$ is a conjunction. It can remain open because of either component. Therefore [GMH2011](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf), p. 184 Conjecture 1 and p. 204 P5, do not by themselves prove that the lower bound was separately unproved. The surrounding mean-value paragraph explicitly states rationality, but that paragraph is not the complete 1970 article.

Likewise, the [Sanna survey’s extracted statement](https://iris.polito.it/retrieve/handle/11583/2962581/579700) of strict positivity for every $j\ge1$ conflicts with $e_1=0$. This boundary error does not choose between possible repairs: a statement starting at $j=2$ might be intended, or the sign qualifier might be erroneous. The original theorem would be needed to decide. Whether the sign is printed or is an extraction defect also remains unverified.

The [2003 paper](https://arxiv.org/pdf/math/0307352), p. 29, still clearly distinguishes the alternating-neighbor assertion from the combined bound. Its negative value for $(-1)^{34}(e_{34}-e_{35})$ is not a negative $e_k$. That earlier conclusion remains valid.

## Same-repository clarification reviewed

I read the owner’s two notes at immutable commit `75fe60b44c9b73913f62e6a7142aade8dd1f9cc0`:

- [SIGN_SOURCE_AMBIGUITY.md](https://github.com/tharunekam/open-math-agents/blob/75fe60b44c9b73913f62e6a7142aade8dd1f9cc0/research/math-fleet/workers/w07/runs/20261130T035513Z/math/SIGN_SOURCE_AMBIGUITY.md), Git blob `d07b5d77ed3867bdb09fcfd590101f140ef03b4e`.
- [MOLLER_PUBLIC_SOURCE_FOLLOWUP.md](https://github.com/tharunekam/open-math-agents/blob/75fe60b44c9b73913f62e6a7142aade8dd1f9cc0/research/math-fleet/workers/w07/runs/20261130T035513Z/math/MOLLER_PUBLIC_SOURCE_FOLLOWUP.md), Git blob `7af32e48f39c76cfcab634805fefc68bb0416316`.

Their logical qualification is correct. They report no recovered original proof and make no claim that the library’s public scans are access-restricted merely because the reader failed.

## Bounded original-source follow-up

The [publisher record](https://link.springer.com/article/10.1007/BF01435412) confirms Herbert Möller’s article, *Mathematische Annalen* 188 (1970), 26–38, DOI `10.1007/BF01435412`. The obtainable page supplied subscription-preview metadata and access options, not the theorem or proof. No access restriction was bypassed.

The official [Göttingen volume record](https://gdz.sub.uni-goettingen.de/id/PPN235181684_0188) was also checked. Its search-index rendering advertises PDF and IIIF exports, but the live reader returned only the site shell through the indexed information view; the base URL returned a reader error. No Möller article page or original theorem text was recovered. These outcomes are retrieval limits, not evidence that the scans are restricted or nonexistent.

A fresh official search-index extract of [OEIS A086811](https://oeis.org/A086811/internal) does separately call nonnegativity unproved. However, the same comment also retains the old integrality-conjecture wording despite the 2011 paper’s Gong remark. Direct current-page access returned HTTP 403. That indexed editorial wording cannot resolve the original theorem question or establish a reliable present-day global status.

## Wording to use going forward

**All-index integrality is established by the verified work. General nonnegativity has not been proved by this work. The retrieved primary passages do not decisively resolve the separate historical status of the lower bound.**

No conclusion is drawn that the lower bound is known, that it is globally open, or that Möller proved only existence and rationality in the entire original paper. Reopening that question would require readable original theorem/proof text, an explicit correction, or a later primary proof with the needed quantifiers. This review adds no sign proof, changes no mathematical source, and includes no original PDF.
