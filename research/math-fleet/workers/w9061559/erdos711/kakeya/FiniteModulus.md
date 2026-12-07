# Choosing a modulus for the exact finite expansion problem

The proposed modular child of Erdős 711(i) asks for some modulus for each choice of its parameters. At fixed positive integers \(n,k,b\), the existence of such a modulus is equivalent, with the same \(k\) and \(b\), to expansion on the integers. Every modulus
\[
p>n,\qquad p>n\lfloor(n-1)/b\rfloor
\]
works whenever the integer assertion holds. The bound on the modulus is independent of progression length. In particular \(p=1+\max(n,n\lfloor(n-1)/b\rfloor)\) suffices and primality is optional. This gives a finite verification domain for each fixed instance. The asymptotic estimate for all large \(n\) remains open.

Write \(E_X(n,k,b)\) for the following statement on \(X=\mathbb Z\) or \(\mathbb Z/p\mathbb Z\). For every \(D\subseteq\{1,\ldots,n\}\) and finite \(A\subset X\) containing a \(k\)-term progression of each difference in \(D\), one has \(|D|\le b|A|\). In the cyclic definition a progression may revisit a residue. This agrees with the quantified predicate in the Lean child.

## Cutting a gap

Let \(A\) be a nonempty set of \(s\) residues on the circle of \(p\) integers, let \(d_*\) be a positive upper bound on the allowed steps, and suppose \(p>d_*s\). Its cyclic successive gaps, including the gap from the last residue back to the first, sum to \(p\). Some gap is strictly longer than \(d_*\). Place the cut immediately before its right endpoint, and take representatives in the interval of \(p\) integers beginning at that endpoint. Any forward step between occupied residues that crosses the cut must traverse the entire gap and therefore exceeds \(d_*\). Every occupied step of length at most \(d_*\) lifts to an integer step of the same length, with the same representatives for every row. Thus all chosen progressions lift at once, with exactly \(s\) occupied integers. A singleton has one cyclic gap of length \(p\).

Strictness is essential for this lifting lemma. With \(p=sd_*\), \(s\ge2\) and \(A=\{0,d_*,\ldots,(s-1)d_*\}\), a progression of step \(d_*\) and length \(s+1\) revisits its first residue. No set of \(s\) integers contains such a progression.

## Transferring a finite counterexample

Any integer configuration projects modulo any \(p>n\), retaining its directions and using at most its original number of occupied sites. Hence any modular expansion assertion implies integer expansion. Conversely, a cyclic violation obeys
\[
1\le |A|\le s_0=\lfloor(n-1)/b\rfloor
\]
because \(|D|\le n\). For \(p>ns_0\) the gap lemma lifts it to an integer violation with the same cardinalities. If \(s_0=0\), a violation is impossible in either setting. This proves the fixed-parameter equivalence and the asserted modulus.

A smaller search interval on the integers follows separately. In an integer violation, choose one progression per direction, discard unused sites, and form the graph joining successive sites of the chosen progressions. Each progression belongs to a single component. Partition the directions accordingly. Since the component site counts sum to the size of the union, some component with directions \(D'\) and sites \(A'\) still satisfies \(|D'|>b|A'|\). In that connected component every gap between successive sites is at most \(\max D'\), since otherwise no edge can cross the gap. Translate the smallest site to zero. Then
\[
\max A' \le (\max D')(|A'|-1)\le n(s_0-1).
\]
Thus for \(s_0\ge1\) it suffices to test anchored sets with at most \(s_0\) points in \([0,n(s_0-1)]\). An integer violation has \(|A'|\ge k\). In particular no such search is needed if \(bk\ge n\).

## Extremal sizes for prescribed directions

For a fixed nonempty \(D\), let \(m_{\mathbb Z}(D,k)\) and \(m_p(D,k)\) be the least supporting cardinalities. Projection gives \(m_p\le m_{\mathbb Z}\). If \(p>\max D\) and
\[
p>(\max D)(m_{\mathbb Z}(D,k)-1),
\]
then equality holds. Indeed any strict improvement on the circle has at most \(m_{\mathbb Z}-1\) points, and its simultaneous lift contradicts integer minimality.

The accompanying exhaustive replay compares independent cyclic and integer progression tests at small parameters, checks simultaneous lifting directly, and includes equality-boundary examples.

## Using the actual progression steps

The same argument gives a smaller sufficient modulus when some of the chosen steps are short. Pick one progression for each \(d\in D\). List \(k-1\) copies of each \(d\), one per forward edge. Let \(B_s(D,k)\) be the sum of the largest \(s\) entries in the list, taking all entries when there are fewer than \(s\). For \(p>\max D\), every configuration on \(s\) residues whose modulus satisfies \(p>B_s(D,k)\) lifts all these chosen progressions at once.

Indeed each edge is a forward arc of length \(d<p\). If a cyclic gap between consecutive occupied sites is crossed, every arc that crosses its interior covers the whole gap. If every gap is crossed, assign each of the \(s\) gaps to one such arc. The assigned gaps have disjoint interiors. The total length charged to an arc is at most its length. At most \(s\) distinct arcs have received a charge, so \(p\), the sum of the gap lengths, is at most \(B_s(D,k)\). Otherwise one may cut in an uncovered gap. This also covers \(k=1\), when the edge list is empty and any cut preserves the configurations.

Consequently the fixed-parameter expansion equivalence already holds whenever \(p>n\) and \(p>B_{s_0}(\{1,\ldots,n\},k)\), with \(s_0=\lfloor(n-1)/b\rfloor\). The bound uses positive integers and needs no primality assumption. For example \(n=100,\ b=2,\ k=2\) gives \(s_0=49\) and \(B_{49}=52+\cdots+100=3724\), compared with the length-independent sufficient bound \(4900\). The statement concerns sufficiency of a modulus for testing expansion, independent of the truth value for these parameters.
