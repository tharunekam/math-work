# Multiplicity-sensitive restrictions on tight prime blocks

Use the notation from [SubsetIncrements.md](SubsetIncrements.md). Let \(r\) be the number of blocks, \(B=\max_i h_i\) their largest positive admissible diameter, and \(\mu\) the largest multiplicity of an identical \(h_i\). Uniformly for sufficiently large old cutoffs, if the total true growth attains its additive lower bound exactly, then
\[
                 r\log(2+r/\mu)\ \ll\ \log(2+B).
\]
In particular \(r\ll \log B/\log\log B\) for pairwise distinct block sizes. Because \(H(k)\) strictly increases for \(k\ge2\), multiplicity of a block size and of its diameter agree.

The distinct-generator estimate is the well-known scale for Hilbert cubes in the primes, proved independently by A. Wood and C. Elsholtz. Here the input subset sums need only omit a residue at the old primes, which holds for a tight sequence of increments of the actual \(Y\). The following proof gives the dependence on multiplicity and the finite old cutoff. It uses Balandraud’s sumset theorem in the prime field. No new result about cubes of primes is claimed. [Elsholtz, Oberwolfach report, 2003](https://publications.mfo.de/bitstream/handle/mfo/2759/Report_03_12.pdf#page=9) · [Wood, *Subset sum “cubes” and the complexity of primality testing*, TCS 322 (2004)](https://dblp.org/rec/journals/tcs/Wood04.html) · [Balandraud, *Addition Theorems in Fp via the Polynomial Method*](https://arxiv.org/abs/1702.06419)

François Brunel already formalized the elementary nonzero-direction bound as `CubesCongruences687.nonzero_directions`. His archived manuscript, lines 3251–3312, applies it to proper cubes with common directions across many prime-owner rows, and gives a construction showing limits of admissibility alone in that setting. We use the same elementary bound with directions forced by equality in the diameter transfer for the true covering function. The larger terminal direction is the true `Y(z)+1`. [Brunel’s immutable research archive](https://github.com/francoisbrunel/open-math-agents/tree/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2)

For sufficiently large \(x\), tightness already implies \(r=O(\log B)\) and \(r^2\le x\). To check the cutoff without assuming \(r\le x\), restrict first to any \(\min(r,x)\) generators. All their subset sums still omit a residue at every old prime. The elementary divisor-product estimate from the preceding note bounds \(\min(r,x)\ll\log(2+B)\); and \(B=O(x\log(2+x))\) by taking admissible tuples of primes above their size. Thus \(\min(r,x)<x\) and \(r^2\le x\) for large \(x\). For bounded \(x\) the implication \(r=O(\log B)\) need not follow from that argument; the asymptotic assertion is for sufficiently large old cutoff. In fact one must exclude arbitrary repeats of diameters divisible by every old prime in a general modular argument.

Fix an odd old prime \(p\) and let \(t\) be the count of nonzero generators modulo \(p\). Divide them into sign classes \(\{a,-a\}\), and place the first member of each class into layer one, its second into layer two, and so on. Denote the layer sizes by \(d_j\). Each layer is a subset of \(\mathbf F_p\) containing neither zero nor two opposite residues. By Balandraud it supplies at least \(\min(p,1+d_j(d_j+1)/2)\) subset sums. The full subset-sum set misses a residue, so summation of the layers by Cauchy–Davenport yields
\[
       \sum_j d_j(d_j+1)/2\le p-2,\qquad \sum_j d_j^2<2p.
\]

For \(r\le p\le c r^2/\mu\) use an absolute small \(c\), for instance \(2^{-16}\). If \(t<r/2\), the zero class alone supplies \(\gg r^2\) unordered colliding index pairs. If \(t\ge r/2\), set \(L=\lfloor t^2/(16p)\rfloor\). Cauchy–Schwarz bounds the number of entries in the first \(L\) layers by \(\sqrt{2pL}<t/2\). More than \(t/2\) entries therefore belong to sign classes of multiplicity greater than \(L\). Counting pairs in those classes produces at least \(tL/4\gg r^3/p\). In either case remove all pairs of identical integer generators, at most \(r(\mu-1)/2\). Our range for \(p\), with the chosen small constant, leaves \(\gg r^3/p\) pairs of unequal integers congruent up to sign modulo \(p\). When the range is empty the crude \(r\ll\log B\) suffices provided \(r/\mu\) is bounded.

For such pairs \(p\) divides the nonzero integer \(|h_i^2-h_j^2|\). Multiplying those differences over all unequal pairs and taking logarithms gives
\[
 r^2\log B\ \ge\ \sum_{i<j,\ h_i\ne h_j}\log |h_i^2-h_j^2|
 \ \gg \ r^3\sum_{r\le p\le cr^2/\mu}\frac{\log p}{p}.
\]
The sum is \(\log(cr/\mu)+O(1)\) by the prime-weighted Mertens estimate. If \(r/\mu\) is sufficiently large this is \(\gg \log(2+r/\mu)\). When the ratio remains bounded the earlier \(r\ll\log B\) applies. All of these prime moduli are below the actual old cutoff for sufficiently large \(x\).

A second independent mathematical review checked the layer estimate, the removal of equal integers, the cutoff, and the prime summation. The connection to the true \(Y\) uses the common original residue rows from the preceding note. Ordinary one-sided minimal diameter is itself superadditive in the increment index: \(H(m+n+1)\ge H(m+1)+H(n+1)\). If the total number of new primes plus one fits below \(x\), Brunel’s one-sided theorem also applies to the combined block. The additional symmetry involving \(Y(z)+1\), and the old-row prefix insertion for larger totals, retain information beyond that single comparison. The full asymptotic order remains undetermined.
