# Prior-art boundary for the queue cumulant and Gaussian-limit results

Checked by `/root` on 2026-12-04, approximately 08:05 UTC. This note distinguishes the current research proof from earlier announced results. It is not a priority certificate.

## Primary sources actually retrieved

1. [Wästlund, arXiv:2602.07563](https://arxiv.org/abs/2602.07563), submitted 7 February 2026. The current arXiv history retrieved in this session lists only v1. Its full HTML states the zero-free disk conjecture and explains how that would imply the square Gaussian limit. The current registered target is the zero-free statement, not merely its Gaussian consequence.
2. [Wästlund's Chalmers Analysis and Probability seminar, 7 April 2026](https://www.chalmers.se/en/current/calendar/mv-analysis-and-probability-johan-wastlund/). The author's published abstract already announces a Gaussian limit when a positive proportion of vertices remain unmatched. It describes the perfect-matching limit as still elusive at that earlier date.
3. [Gilles Mordant, *A central limit theorem for the random assignment problem*, arXiv:2608.05123](https://arxiv.org/abs/2608.05123), submitted 5 August 2026. The indexed primary abstract concerns independent **uniform-distribution entries** in a square array. Here “uniform” names the entry distribution; it does not by itself assert uniformity over rectangular dimensions. The abstract gives the square Gaussian limit and describes an optimal-dual-potential construction and a directed-tree factor. The full text was not accessible through the retrieval tool in this session, so this review does not delimit every theorem in that paper.
4. [Wästlund's Lund talk, 24 September 2026](https://www.maths.lu.se/kalendarium/?evenemang=workshop-complexity-problems-theoretical-computer-science-neural-networks-clt). The university-hosted author abstract explicitly sets the edge costs to independent mean-one exponentials, credits Mordant with a Gaussian limit, and announces a lattice-path description of the distribution, efficient sampling, and another CLT proof. This is direct prior evidence for the square **exponential** Gaussian limit as well as an exact sampling approach. We have not retrieved the underlying lattice-path manuscript.

## Consequences for attribution

The square exponential CLT must not be described as a newly solved open problem by this fleet. The new queue derivation and any CLT consequence should acknowledge both Mordant and Wästlund's earlier announcements. Likewise, an exact positive queue/path representation is not automatically a new sampling discovery; an author-announced path sampler predates this work.

The current all-dimension manuscript claims fixed-order cumulant bounds uniform over every admissible triple and standardized Gaussian convergence along **arbitrary** dimension sequences with matching size tending to infinity. That scope includes regimes beyond the positive-unmatched-fraction description in the April abstract. This comparison is only a comparison of the retrieved statements. Absence from an abstract does not establish absence from the literature, so no first-proof or priority claim is justified here.

The full finite-size zero-free disk remains a separate mathematical obligation. Fixed-order or slowly growing-order cumulant estimates do not supply a proof of all power-trace inequalities for each fixed matching size, a complete Lean proof of the registered theorem, an official checker verdict, or an upstream acceptance.
