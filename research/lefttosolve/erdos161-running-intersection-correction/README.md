# Correction: tree gluing needs the running-intersection property

This note corrects the gluing claim in W163's earlier
`affine/gluing/TREE_GLUING.md`. The earlier hypotheses (tree intersection
graph and connected constraint graph on each adjacent overlap) are not
sufficient: they do not ensure that a vertex occurring in two nonadjacent
bags occurs in every bag along the path between them.

## Counterexample to the earlier statement

Take three bags
\[
X_1=\{a,b\},\qquad X_2=\{b,c\},\qquad X_3=\{c,a\},
\]
and let the constraint graph have the three edges
\(ab,bc,ca\). The bag-intersection graph is the path
\(1-2-3\); both adjacent overlaps are singletons, hence connected. Give
the three edges labels
\[
g(ab)=0,\quad g(bc)=0,\quad g(ca)=1.
\]
Each bag contains exactly one constraint edge, so each restriction is
locally a coboundary. But globally no potential exists: summing
\(g(xy)=p(x)+p(y)\) around the triangle gives
\(0+0+1=0\), a contradiction. The vertex \(a\) occurs in bags 1 and 3
but not bag 2, exactly the missing consistency condition.

## Corrected theorem

Let \(X\) be finite, \(E\subseteq\binom X2\), and
\(g:E\to\mathbb F_2\). Let \((X_i)_{i\in V(T)}\) cover \(X\), with
every edge of \(E\) contained in some bag. Suppose:

1. the bag-intersection graph \(T\) is a tree;
2. for every tree edge \(ij\), the graph with vertex set
   \(X_i\cap X_j\) and all \(E\)-edges internal to that intersection
   is connected (a singleton is allowed);
3. (**running intersection**) for each \(x\in X\), the set
   \(\{i:x\in X_i\}\) induces a connected subtree of \(T\);
4. for each \(i\), there is \(p_i:X_i\to\mathbb F_2\) such that
   \(g(xy)=p_i(x)+p_i(y)\) for every \(xy\in E\) internal to \(X_i\).

Then there is \(p:X\to\mathbb F_2\) with
\(g(xy)=p(x)+p(y)\) for all \(xy\in E\).

### Proof

Root \(T\). Process bags away from the root. Suppose bag \(i\) has
parent \(j\), and the parent potential has already been adjusted.
On \(Y=X_i\cap X_j\), the difference \(p_i+p_j\) has zero difference
across every constraint edge, because both local potentials represent
the same edge-label function. By connectedness of the overlap constraint
graph, this difference is constant on \(Y\). Add that constant to
\(p_i\), making the two potentials agree throughout \(Y\).

This adjustment preserves all previously established agreements. Indeed,
if a vertex \(x\) lies in the current bag and in an earlier bag other
than its parent, the running-intersection property forces \(x\) to lie
in the parent bag as well. Thus every earlier agreement involving a
vertex of the current bag is already mediated by the parent overlap.
After all bags are processed, any two bags containing \(x\) are joined
by a path all of whose bags contain \(x\); agreement along consecutive
overlaps makes the adjusted value at \(x\) independent of the chosen
bag. Define \(p(x)\) to be this common value. Each edge is contained in
a bag, where the local identity proves the required global identity. QED.

## Exact scope for the Erdős 161(i) program

The corrected statement is a valid compatibility lemma for a genuine
tree decomposition (the running-intersection axiom is the standard
decomposition condition). It does **not** establish that the minimal odd
circuit supports of an arbitrary 16-point configuration admit such a
decomposition. Nor does it settle the mixed triple Ramsey endpoint.

A viable next use is therefore conditional: first construct a tree
decomposition of the circuit-support constraint graph with connected
overlap constraints; only then invoke this gluing theorem. If the
decomposition has disconnected vertex-occurrence subtrees, the triangle
counterexample above shows that local feasibility cannot be glued from
the stated overlap data alone.

Verification status: this is a paper proof and explicit finite
counterexample, not a Lean-checked result. No official root checker or
submission is claimed.
