# Superpolynomial size of literal-term programs on high-density directions

Let \(H\) be a set of \(h\) directions of a square-free cube graph, and let their average edge density exceed \(1/2+\epsilon\), where \(0<\epsilon<1/2\). A literal term is the conjunction of any fixed collection of bit tests \(x_j=b_j\) on transverse coordinates. A program instruction may query such a term and output one of two specified group elements. Count the number of distinct literal conjunctions queried by each row. Any one term may be queried repeatedly, at arbitrary positions and with different conditional group outputs. Negated terms are permitted by exchanging the two outputs. Every row may have its own program, order, terms, acceptance set and length.

**Theorem.** Fix a finite nilpotent group \(G\) and an integer \(d\ge1\). If the rows indexed by \(H\) are computed by such programs over \(G\) with mean distinct-term count \(\bar s\), then
\[
 \bar s\ \ge c(G,d,\epsilon){h-1\choose d}
\]
for all sufficiently large \(h\), with \(c(G,d,\epsilon)>0\) independent of the ambient dimension. The same conclusion holds for an arbitrary Boolean readout of a fixed number of nilpotent factors from a fixed finite list, counting distinct terms across all factors of a row.

Consequently, the mean size of a polynomial over \(\mathbb F_p\) specified as a sparse sum of literal terms exceeds every fixed polynomial in \(h\) along any such high-density sequence, for each fixed prime \(p\). Here coefficients and arbitrary final predicates on the residue are allowed. In particular a fixed polynomial bound on the length of a row's XOR-of-AND representation permits only \(n^{o(1)}\) such rows of density greater than \(1/2+\epsilon\) in dimension \(n\), even if the remaining rows have unbounded complexity. This applies to the number of terms in the full algebraic normal form as well as to the minimal representation allowing negated literals.

## A geometric face restriction

Choose a uniform \(m\)-subset \(S\subseteq H\) and freeze every outside bit independently and uniformly. Conditional on \(i\in S\), let one of row \(i\)'s terms contain \(w\) distinct literals, of which \(u\) concern coordinates in \(H\). Contradictory terms are constant zero and repeated literals can be removed. If \(X\) counts its free coordinates, then \(X\) has the hypergeometric law for a sample of \(m-1\) drawn from a population of \(h-1\) with \(u\) marked positions. Conditional on that free set, its frozen bits agree with the term with probability \(2^{X-w}\). Thus the probability of a surviving term of width at least \(d\) is exactly \(\mathbb E[1_{X\ge d}2^{X-w}]\). If \(m-1\ge d\), it is at most
\[
 2^{m-1-w}\mathbb E{X\choose d} =
 2^{m-1-w}{u\choose d}\frac{{m-1\choose d}}{{h-1\choose d}}
 \le 2^{m-1}\frac{{m-1\choose d}}{{h-1\choose d}}.
\]
The last inequality uses \({u\choose d}\le 2^w\). Sum this over the distinct terms of each selected row and average over the random set. The probability \(\pi\) of any such surviving term, with arbitrary dependencies among rows or terms, obeys
\[
 \pi\le m\bar s\,2^{m-1}\frac{{m-1\choose d}}{{h-1\choose d}}.
\]

## Comparing the restricted graph to bounded-degree rows

Choose \(m>d\) once and for all. On a face without a surviving width-\(d\) term, every live query has degree at most \(d-1\) in each prime field. For a Sylow subgroup \(P\) of \(G\), expand the group-algebra product as in *group_program_rows.md*. The augmentation ideal satisfies \(I^{|P|}=0\); at most \(|P|-1\) nonconstant query polynomials are needed in any nonzero term. The group's basis coefficient functions on the face therefore have degrees at most \((|P|-1)(d-1)\). All primes, components and readouts are handled on this one face. This holds also for \(d=1\), when every query is constant.

The simultaneous bounded-degree result of *finite_group_rows.md* implies that for sufficiently large fixed \(m=m(G,d,\epsilon)\), every square-free \(m\)-cube of these exact row types has density at most \(1/2+\epsilon/2\). Indeed at most constantly many rows can exceed \(1/2+\epsilon/4\), and the rest are individually at most that threshold. An arbitrary restricted graph has density at most one. Its expected density is the original mean on \(H\) by the common uniform freezing, so
\[
 1/2+\epsilon < (1-\pi)(1/2+\epsilon/2)+\pi.
\]
It follows that \(\pi>\epsilon/(1-\epsilon)\) and the theorem holds with
\[
 c=\frac{\epsilon}{(1-\epsilon)m2^{m-1}{m-1\choose d}}.
\]

For a cyclic additive group of prime order a literal-term instruction simply adds its coefficient when the term holds. To quantify the individual-row consequence, fix \(A\). If a set of \(h\) individually high rows each has at most \(n^A\) instructions, the bound gives \(h=O_{A,d,\epsilon,G}(n^{A/d})\) for each \(d\ge1\). As \(d\) is arbitrary, \(\limsup_{n\to\infty}\log(\max(1,h))/\log n=0\). A persistent excess in the whole graph requires linearly many individually high rows at a slightly smaller positive threshold, so it cannot occur when all row programs have polynomial size.

Run `node conjunction_restriction.js` and compare stdout with `conjunction_restriction.json`. The replay checks the exact survival probabilities and the unbiased mass of the retained face over 25,708,410 term/face pairs, including the conditional distribution with a specified row selected. The theorem is a mathematical result for the stated circuit class. The unrestricted Erdős 86 bound remains open.
