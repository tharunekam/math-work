# Disjoint short arithmetic relations forced by dense progression incidence

Written finite structural lemma, not Lean verification or a solution of the unrestricted problem. It uses only the incidence graph and applies to arbitrary independent starts, not just CRT-compatible starts.

## Quantitative relation packing

Let D be a set of m positive integer directions at most n. Choose one k-term progression of each d in D, and let A be their union of s sites. Work either over the integers or modulo q, with all k sites of each row distinct (for example q prime > max(n,k-1)). Assume m,s>0 and put

    a = floor(k/2), c = floor(k*m/(4*s)).

Suppose a,c >= 2 and choose any positive integer t such that

    a*(c-1)*((a-1)*(c-1))^(t-1) > m.                 (1)

Set r=2t. There are at least ceil(m/(2r)) pairwise disjoint nonempty supports J contained in D, each of size between 2 and r, carrying a relation

    sum_{d in J} h_d*d = 0       (over Z)
    sum_{d in J} h_d*d = 0 mod q (over Z/qZ),

where each integer h_d satisfies 1 <= |h_d| <= k-1. In the modular case the same relations hold over Z if q > r*(k-1)*n. More strongly, every subset of D of at least m/2 rows contains such a relation. The supports from the packing give linearly independent vectors over Q, since they are disjoint and nonzero; in the modular case independence refers to the coefficient vectors, not necessarily integer equalities of the directions.

### Proof

Fix any m' >= m/2 retained rows. Construct the simple bipartite graph on those rows and all s original sites, with one edge for each membership. It has k*m' edges by the distinct-site assumption. Repeatedly delete any row of current degree < a or any site of current degree < c. If all vertices disappear, count edges when their first endpoint is deleted. Their total is at most

    (a-1)*m' + (c-1)*s < (k/2)*m' + k*m/4 <= k*m',

contradicting the original edge count. Hence there is a nonempty subgraph with minimum row degree a and site degree c.

From a row vertex there are at least a*(c-1)*((a-1)*(c-1))^(t-1) nonbacktracking walks of length 2t, ending at row vertices. If the graph has no simple cycle of length at most 4t, each such walk is a simple path: a repeated vertex would contain a simple cycle of length <=2t, because immediate backtracking is excluded. Two distinct paths from the fixed root cannot have the same endpoint, since their union would contain a simple cycle of length <=4t (a forest has a unique simple path between each vertex pair). Their distinct endpoints would therefore outnumber the m original row vertices by (1), impossible. Thus there is a simple alternating cycle of length 2l with 2 <= l <= 2t.

List its rows d_i and sites v_i so that row d_i contains v_{i-1} and v_i, cyclically. Choose their unique indices j_i and j'_i in [0,k-1] in the selected progression. Then v_i-v_{i-1}=(j'_i-j_i)*d_i in the ambient group. Sum around the cycle; all starts cancel, and distinct sites ensure nonzero coefficients of absolute value <=k-1. The simple cycle uses distinct rows. The bound q>r*(k-1)*n forces an integer sum congruent to zero to be exactly zero.

Remove these l rows and repeat on the remaining family while at least m/2 rows remain. The same a,c,t apply throughout because s is the original site count, and the preceding argument applies to every retained subset of that size. More than m/2 rows have been removed when the process stops, each support of size <=r, hence at least ceil(m/(2r)) disjoint supports. This proves all assertions.

## Consequence for the modular expansion child

If |D| > b|A| then s < m/b (discarding unused sites only helps). The same proof works with c=floor(k*b/4), using c*s <= k*m/4. For k,b of size n^eta with fixed eta>0, both a and c grow, and the product (a-1)(c-1) has order n^(3eta). Since m<=n, one can choose t=ceil(1/(3eta))+2 for all sufficiently large n. Consequently every violation of the expansion inequality has a packing of a positive fraction of m disjoint bounded-support arithmetic relations (support at most 2ceil(1/(3eta))+4, coefficients below k). It also has no relation-free subfamily of at least half its directions for these parameters. The same conclusion holds if k,b are integer ceilings of n^eta, and the integer relation version follows for q>r*(k-1)*n. These are necessary conditions only; the unrestricted direction family may contain many short relations. No improvement in the known general matching exponent, historical novelty, or near-linear asymptotic is asserted.

For integer directions that are distinct primes all exceeding k-1, a support of size two is impossible: from h_p*p=-h_q*q, coprimality forces q|h_p, contradicting 0<|h_p|<k. Equivalently the incidence graph has no 4-cycle. The same applies over a modulus with the stated integer lifting bound.

## Deterministic audit

Run node check_short_relation_packing.js (the exact source was executed in the JS runtime before committing). The replay builds actual cyclic progressions avoiding two residues for each of 16 primes 29 through 97, using k from 9 through floor((p-1)/3) in steps of 3 and eight start formulas. All are deficient at b=1. It constructs the pruned graph, explicitly extracts a simple cycle, checks the indices, congruence, size bound and disjointness, and continues until more than half the rows are removed.

Result: 528 configurations, 528 completed packings, 9592 cycles, 19184 nonzero coefficients, zero failures. All extracted cycles have two rows in this test suite; it checks the modular congruence case only, not the large-modulus integer lift or longer-cycle case. The proof above, not this audit, establishes the general lemma. No Lean or stock verdict is claimed.
