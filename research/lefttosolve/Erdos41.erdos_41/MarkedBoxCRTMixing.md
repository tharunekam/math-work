# Adaptive marked-box CRT mixing of exact sum and recurrence coordinates

Written partial theorem, not kernel-verified. This extends PrimeRadixConditionalMixing.md to arbitrary selected records with rank/physical marks and partitions chosen AFTER the common radix is known. It uses exact arithmetic and is applicable to the recurrent marked translations of MarkedShellRecurrence.md, not just unconditioned independent pair sums. It does not prove the root.

## Finite theorem

Let F be a nonempty finite set of distinct integers in an interval of diameter N. Each x in F has a deterministic mark m(x) in {0,...,2^L-1}^k, k>=1, L>=0. Marks need not be injective or monotone. Put probability weights w(x)>=0 on F, c=sum w(x)^2. Fix d>=1 and Q>=2 and s pairwise coprime radices q in [Q,2Q], each coprime to d.

A box is a product of k integer half-open intervals in the mark space. Let P range over all partitions of the marked records into at most K boxes, meaning every record belongs to exactly one box (overlap on empty points is harmless). Partitions may depend on q, all records and their residues. For each partition let mu_{P,q} be the joint law of (box label, x mod d, x mod q), and nu_{P,q} the same (box label, x mod d) marginal times the uniform q-law. Then

    (1/s) sum_q sup_P TV(mu_{P,q},nu_{P,q})^2
      <= K [2(L+1)^2]^k (4dQ^2+13N)c/(4s).                 (1)

In particular for all but a fraction at most the right side divided by epsilon^2 of the radices, EVERY partition of the prescribed complexity has conditional TV <= epsilon. There is no union bound over the number of possible box endpoints. The conditioning can include any fixed finite number of different rank coordinates, physical coordinates (discretized exactly), or other predetermined integer marks. This is not a claim for arbitrary adaptive subsets with no bound on their mark-box complexity.

## Proof

Translate the integer coordinate into [0,N], which does not change any Fourier magnitude or total variation. For any subset B of the records, define the unnormalized polynomial f_B(t)=sum_{x in B} w(x) exp(2 pi i xt). Let

    E_q(B)=dq sum_{r mod d, u mod q}
       |mu_B(r,u)-mu_B(r)/q|^2,

where mu_B is the restricted, not renormalized, mass. Finite Parseval identifies E_q(B) with the sum of |f_B(z/(dq))|^2 over residues z modulo dq not divisible by q. In particular E is a squared Hilbert-space norm of a linear function of the restricted weights. The frequencies for all q are distinct and circularly separated by at least 1/(4dQ^2); this follows from pairwise coprimality as in PrimeRadixConditionalMixing.md. Integrate the fundamental theorem of calculus for |f_B|^2 over disjoint arcs of this separation length and use Cauchy and Parseval on f_B and its derivative. The result is

    sum_q E_q(B) <= (4dQ^2+4 pi N) sum_{x in B} w(x)^2
                 <= (4dQ^2+13N) sum_{x in B} w(x)^2.       (2)

The last Parseval uses distinct INTEGER coordinates, not distinct residues.

Let D be the complete family of dyadic mark boxes, products of aligned dyadic intervals of lengths 2^j, 0<=j<=L. For each fixed vector of k lengths the boxes partition all records. Thus summing (2) over all dyadic boxes gives

    sum_q sum_{B in D} E_q(B)
       <= (L+1)^k (4dQ^2+13N)c.                          (3)

Every integer interval in [0,2^L) splits into at most 2(L+1) disjoint aligned dyadic intervals (take maximal contained dyadic intervals; at each length at most two can be maximal). Every mark box therefore splits into at most b=[2(L+1)]^k disjoint dyadic boxes. For any partition P, Cauchy in the Hilbert-space representation of E gives

    sum_{C in P} E_q(C) <= b sum_{B in D} E_q(B).

Indeed a nonempty dyadic piece cannot occur in two partition cells, as the cells are disjoint on records. Empty pieces contribute zero. This inequality holds simultaneously for all P even if they depend on q. Finally, Cauchy over the at most Kdq joint probability cells gives

    4 TV(mu_{P,q},nu_{P,q})^2 <= K sum_{C in P} E_q(C).

Taking the supremum first, then summing over q and using (3), proves (1).

## Consequences for exact B3 records across scales

For an integer B3 row of size m comparable to X^(1/3) in an interval of length O(X), choose the uniform law on ANY selected family of distinct unordered triple records of cardinality at least beta*m^3. Their integer sums are distinct (including repetitions), hence have c=O_beta(X^-1), and diameter O(X). Marks may be the ordered three ranks, or integer physical values and ranks, or any fixed number of prescribed functions of these. For selected pair records of size at least beta*m^2 the same statement holds with c=O_beta(X^-2/3), because B3 implies B2 by padding both sides with one common element. Positive differences of selected distinct unordered pairs are also distinct, by B2. No randomness or independence is imposed on the selected record family.

Let q run over primes in [Q,2Q], Q=floor(X^theta), and fix d<=X^eta (discard primes dividing d). By the prime number theorem s is comparable to Q/log Q for fixed positive theta and fixed eta. If marks are polynomially bounded then L=O(log X). For a selected record family of size Omega(X^a), a=1 for triples or a=2/3 for pairs, (1) becomes

    mean_q sup_P TV^2
       <= C K (log X)^(2k+1)
          [X^(eta+theta-a)+X^(1-a-theta)].                (4)

Consequently for triple records, if 0<theta<1-eta and K<=X^kappa with kappa<min(theta,1-eta-theta), almost all primes have o(1) conditional TV, uniformly over ALL adaptive mark partitions of this size. With d=1, theta=1/2, this permits K=X^(1/2-epsilon). For selected pairs, require 1/3<theta<2/3-eta and kappa<min(theta-1/3,2/3-eta-theta); at d=1 and theta=1/2 this permits K=X^(1/6-epsilon). These are additional conditioning results, not improvements on the small-Q unmarked pair regime of PrimeRadixConditionalMixing.md.

For a predetermined family of O(log X) dense triple record sets with heights X_i in [X,X^r] for fixed r, the same q~X^theta simultaneously works with the same exponent for K: in (4) before replacing X_i by X, the two terms are dQ/X_i and 1/Q. The extra logarithmic family factor is absorbed by the strict exponent margins. For pairs the corresponding terms are dQ/X_i^(2/3) and X_i^(1/3)/Q, so the common-prime statement holds when theta>r/3 and kappa<min(theta-r/3,2/3-eta-theta). These assertions follow by summing the mean upper bounds before Markov, so the good set of q is common, and partitions for each family member can be selected separately after q is known.

## Marked recurrence application and limit

In MarkedShellRecurrence.md, a fixed pattern of h triple-sum translates can have Omega(X) distinct translation coordinates on a critical shell. Take F to be precisely those translation integers, with uniform weights. Each x determines its full 3h marked vertex ranks by exact B3 uniqueness. The theorem applies unchanged with k=3h, even after retaining any fixed positive fraction by a predetermined selection (for example requiring all vertices to be macroscopically separated). A common prime q~sqrt(X) thus mixes the translation residue jointly with every adaptive rank-box partition of size <=X^(1/2-epsilon). Across a bounded power band it holds for logarithmically many such marked recurrent patterns with uniformly positive translation density. It does not claim that the individual marked vertices have uniform residues.

The new point is that even a post-selected coarse rank partition cannot force a positive conditional arithmetic discrepancy on typical common radices for the dense recurrent translations. A proof strategy seeking such a discrepancy must use exceptional moduli, more complex marks, finer partition complexity, or exploit relations involving the marks' own residues rather than the translation residue alone. The necessary lower mass of physically short pairs remains unproved. Neither this theorem nor a finite depth optimum establishes the unbounded cubic budget statement.

Regression: verify_marked_box_crt_mixing.js, deterministic exact BigInt residue-count checks (no floating Fourier calculations): 44 B3 rows, 88 weighted triple/pair configurations, 47,234 dyadic group/sampling checks, 8,754 dyadic-cover and energy checks, 1,584 partition and TV checks. The finite tests check the exact consequences of the inequalities, not the analytic proof or the root.
