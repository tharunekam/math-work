# Local random-forcing descent via synchronized finite supports

Status: complete written conditional ZFC theorem, not a proof of Erdős 595 and not a registered submission. This is a new probability-algebra counterpart to VertexLocalForcingDescent.md. It avoids assuming that the forcing conditions have four-way compatibility. No finite-agent source or certificate is changed.

## The criterion

Let I be any ground set. On the fair coin product 2^I use the product probability algebra (the completion modulo null sets of the cylinder sigma algebra), with random forcing given by its nonzero elements. Let V be a ground set and p a positive condition. Suppose p forces a simple graph G on V to be K4-free and not countably triangle-free coverable.

For every distinct u,v let B_uv be the Boolean value of "p holds and uv is an edge of G", represented by a measurable event modulo null sets. Suppose there are ground countable S_v ⊆ I with B_uv in the coordinate probability subalgebra on S_u ∪ S_v. (One may first add a countable support for p to every S_v.) For each v assume we have a sequence F_v(n) of finite subsets increasing to S_v.

Require the following synchronization hypothesis: for every u ≠ v with B_uv nonzero, there is an N such that for all n≥N,

    F_u(n) ∩ S_v = F_v(n) ∩ S_u.          (A)

Then there is a ground-model K4-free graph with no countable triangle-free cover.

Only the hypotheses on the supported Boolean values and synchronization are new obligations on the forced graph. They are not automatic for an arbitrary random-forcing name.

## Ground graph and the four-clique test

For each n form H_n on the ground vertices (v,a), where a is a function F_v(n) → 2. Let C_a denote the cylinder of assignments extending a. Join (u,a),(v,b) exactly when:

* u≠v and a,b agree on their common domain;
* the identity (A) holds at n for u,v;
* μ(B_uv ∩ C_a ∩ C_b) / μ(C_a ∩ C_b) > 5/6.

The denominator is positive by compatibility, and this is a symmetric, irreflexive definition. Let H be the disjoint union of the H_n.

Suppose four vertices (v_i,a_i), 0≤i<4, in one H_n formed a clique. The v_i are pairwise distinct, and the four finite assignments have a compatible union a*. Put C*=C_(a*), a cylinder of positive measure. For a pair i,j, any coordinate of F_v(k)(n) for k distinct from i,j that lies in S_v(i) also lies in F_v(i)(n), by (A) for the pair k,i; likewise for j. Consequently the restriction of a* to S_v(i) ∪ S_v(j) is exactly a_i ∪ a_j. All new coordinates fixed by a* are outside the support of B_v(i)v(j).

Independence of disjoint coordinate subalgebras gives

    μ(B_v(i)v(j) | C*) = μ(B_v(i)v(j) | C_a(i) ∩ C_a(j)) > 5/6.

This identity can also be checked by factoring the additional finite cylinder, which is independent of B_v(i)v(j) and C_a(i)∩C_a(j). The conditional union bound for the six complements yields

    μ( intersection_{i<j} B_v(i)v(j) | C* )
      ≥ 1 - sum_{i<j} μ( complement B_v(i)v(j) | C*) > 0.

But each B implies p, and p forces that no four distinct vertices form a clique. Hence the meet of those six Boolean values is zero, contradiction. Thus every H_n and H are K4-free. Strict >5/6 is essential to this union-bound argument; no condition in the random forcing is asserted to have finite linkedness.

## Detecting all actual edges with countably many vertex lifts

Fix u,v. Write T=S_u∪S_v and D_n=F_u(n)∪F_v(n). The finite-coordinate partitions on D_n exhaust the cylinder sigma algebra on T. Let g_n be the conditional probability of B_uv on each atom of that finite partition.

For clarity the needed measure fact follows directly by cylinder approximation. For every ε>0 choose an event A supported on a finite subset of T with μ(A symmetric-difference B_uv)<ε. Such events are dense in measure in the coordinate probability algebra, by the definition of the product sigma algebra and its completion. For all sufficiently large n, A is measurable on D_n; by conditional expectation contraction,

    ||g_n - 1_(B_uv)||_1
      ≤ ||E(1_(B_uv)-1_A | D_n)||_1 + ||1_A-1_(B_uv)||_1
      < 2ε.

It follows that μ(B_uv ∩ {g_n≤5/6}) tends to zero (on this event the absolute difference is at least 1/6). For every N, the event B_uv ∩ intersection_{n≥N}{g_n≤5/6} therefore has measure zero. Equivalently the Boolean value B_uv lies below the countable join of the events {g_n>5/6} for n≥N. This is a ground probability-algebra identity, so it does not require simultaneously excluding a potentially uncountable union of exceptional null sets.

In the generic extension containing p, the canonical random assignment r defines maps f_n(v)=(n,v,r restricted to F_v(n)) into H. For every actual edge uv, its Boolean value B_uv belongs to the generic filter, and the synchronization condition holds beyond some ground N. The countable join identity and genericity give some n≥N at which g_n>5/6 for the actual finite cylinder. Thus f_n(u)f_n(v) is an edge of H. The argument applies to each ground pair, hence to every edge in the extension, since V is a ground set. We have exactly the countable edge-detecting lifts from VertexLocalForcingDescent.md.

If H admitted a countable triangle-free cover in the ground model, its layers would remain triangle-free in the extension, since triangles have only three ground vertices. Pull the j-th layer back along f_n and intersect with G. These layers, indexed by (n,j)∈N², are triangle-free (a triangle would map to three distinct pairwise adjacent vertices) and cover G. Contradiction. Hence the ground graph H is a witness; it is infinite since a finite graph admits a finite cover.

The same proof for a forbidden K_s uses threshold 1-1/binomial(s,2), and for a required monochromatic K_r uses the identical pullback argument.

## Concrete support families satisfying synchronization

1. If S_v=R∪T_v with a fixed countable R disjoint from all T_v and T_u∩T_v finite for distinct vertices, enumerate R once and use its common length-n prefix. Independently enumerate each T_v and use its length-n prefix. The finite private intersections are eventually exhausted on both sides. In particular the supports can be an arbitrarily large sunflower of countable sets, with arbitrary countable common information and independent private random inputs at vertices.
2. More generally, if there is a ground map h:I→N such that S_v∩h^{-1}({k}) is finite for every v,k, take F_v(n)=S_v∩h^{-1}([0,n]). This gives (A) at every n, even for infinite pairwise intersections. The condition need only hold on the union of the supports, so values elsewhere are irrelevant.
3. A point-countable support system (every coordinate belongs to at most countably many S_v) has such an h. The incidence bipartite graph on V and the used coordinates has countable degree at every vertex, so every connected component is countable (a countable union of countable finite-distance levels). Choose an injective numbering into N of the coordinates in each component and reuse numberings in different components. Each S_v lies within one component. A fixed common countable R can be allowed in addition, by numbering R injectively using even numbers and the remaining components using odd numbers.

For finite supports the second condition holds with a constant h. These examples permit arbitrary cardinalities of V and I. They complement the earlier descent under countably linked measure algebras, which only required separability, and do not claim that an arbitrary product measure algebra has that property.

## Why synchronization cannot simply be omitted

A finite test shows that naive local conditional probabilities alone do not ensure K4-freeness of the extracted graph. On three independent fair bits let A be the event that all three are one (measure 1/8). On vertices 1,2,3,4 let B_12=A^c, B_34=A, and let the four remaining edge events be the entire space. The random graph is K4-free in every outcome. Give vertices 1 and 3 support consisting of all three bits, and vertices 2,4 empty support. At one truncation take F_1 empty and F_3 all three bits, with the other two F empty; use the all-one assignment at vertex 3. All four finite assignments are compatible and every one of the six local conditional probabilities exceeds 5/6 (7/8 on 12, 1 elsewhere). The naive extraction therefore includes a K4, since the extra conditioning imposed by vertex 3 makes B_12 impossible. The synchronization test forbids this example at that truncation. This is a check of the proof mechanism, not a claim that (A) is necessary for every possible extraction.

## Root frontier

An actual forced graph resisting countably many colours with these support properties would settle Erdős 595 in ZFC via the explicit ground graph. No such name has been constructed here. In particular Shelah Sh289 Lemma 5.1 uses a different forcing, whose incompatibility and possible-edge envelope obstructions were recorded in ForcingReflection.md; its relative consistency theorem is not an unconditional witness. The next obligation is a construction or an extraction not depending on unsupported local decisions. The present proof is only written mathematics; no Lean forcing or probability-algebra formalization, exact upstream root replay, submission, or credit is claimed.

Base checkpoint: baba95309e127a3895a8b6eca958a3f11f863cff. The pinned numerical pilot and supplemental 4096 catalogue transitions recorded there remain distinct from a complete numerical catalogue or the full 29-edge graph theorem.
