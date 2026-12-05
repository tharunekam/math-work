# An induced three-vertex Johnson path has a unit star minor

Consider integral restrictions A,D of successive oriented simplicial boundary maps on the same middle labels with AD=0. Let r,s,t be three selected lower rows of equal cardinality q whose Johnson adjacency graph is the induced path r—s—t. Let H be all retained middle labels incident to any of these rows. **D restricted to H contains a physical unit minor of full rational rank.** Higher and intermediate faces need not all be retained. The signs may be switched independently at physical chain coordinates. A rank-zero matrix uses the empty minor.

## Middle and upper geometry

Since r and t differ by two replacements, one can write

    r=K+b+x,   s=K+a+b,   t=K+a+y

for distinct a,b,x,y outside K. The only possible multiply incident middle labels are Y₁=K+a+b+x between r,s and Y₂=K+a+b+y between s,t. No middle belongs to both endpoint stars. The only upper simplex containing both r and t is U=K+a+b+x+y; it also contains s.

Delete the Y₁ row from D_H if it is present. The identity A_r D=0 expresses it as an integral combination of private r-middle rows: its coefficient A_r[Y₁] is a unit and no other multiply incident middle occurs in r. Likewise delete a present Y₂ by A_t D=0. The surviving matrix has the same rational rank. Any full-rank unit minor of it already consists of actual rows and columns of the original D_H.

For any retained upper simplex T and a selected row u contained in T, there are exactly two possible intermediate faces between u and T. The u-row of AD=0 shows either both are retained with cancelling terms or neither is retained. Call u active for T in the first case. If T contains two adjacent selected rows and one is active, the middle union of the two must be retained and the other row is active. The set of selected rows contained in T is connected in the path whenever it is nonempty: the only nonadjacent pair is r,t and its union U contains s. Hence every active upper column on H has one active interval. For one active vertex it has two private incidences. For two adjacent active vertices the common middle row is deleted and they leave one private incidence each. For three active vertices T=U, the two shared middle rows are deleted, s has no private incidence, and r,t each have one. A partially absent shared-middle case cannot create an additional private term, because adjacent activity would force that middle present. Thus every nonzero retained column has exactly two private incidences.

## Signs

Choose λ_r,λ_s,λ_t∈{−1,1} such that the linear combination w=λ_r A_r+λ_s A_s+λ_t A_t vanishes on both *present* shared middle labels. Each constraint relates two unit signs on a forest, so this is possible. On every private middle row h, w_h=±1. The identity wD=0 therefore makes the two nonzero entries of each retained private column opposite after gauge by w_h. The resulting matrix is an ordinary directed graph incidence with optional zero columns. A spanning forest gives a unit minor of its full rank.

For an explicit check of the only exceptional upper U, order K first, then a<b<x<y. Set ε=(−1)^|K|. At Y₁ the r,s coefficients are (ε,ε) and at Y₂ the s,t coefficients are (ε,−ε). Take w=A_r−A_s−A_t. At private K+b+x+y and K+a+x+y both w-coefficients are ε, whereas the two U entries in D are ε and −ε. Their gauged entries are +1 and −1. Consistent reordering of vertices only switches coordinate signs.

## Row trees and seed for taller ranks

The identical proof works for an induced forest of independent selected rows when for every retained upper simplex the set of selected rows lying in it is either empty or connected in the forest. Shared middle labels are individual forest edges: a triple of rows sharing a middle would form a triangle. Delete these rows by solving A_iD=0 from the leaves inward; equivalently the signed incidence on shared coordinates has a unit tree pivot. Choose the signs λ along the same forest. A nonzero upper column forces every node of its connected induced subtree active, and each node has at most two incident active shared edges. The subtree is a path (a singleton is allowed), with exactly two private endpoints. Thus the fully reduced matrix is again directed graph incidence with a maximal unit. In particular any set of lower rows forming a geodesic path in the full Johnson graph qualifies: two rows inside one upper simplex have distance at most two, and for distance two the intermediate row of a shortest Johnson path lies inside their union.

For a rationally independent row set the number of chosen rows lower-bounds the rank drop after removing H from the middle column list. With the unconditional all-grade rank-eleven basis theorem and the existing exceptional-column selection lemma, an induced three-vertex path in a rank-fourteen chart settles the middle-column choice. If an independent row basis has no induced three-vertex path its adjacency graph is a disjoint union of cliques. Every column touches at most one of these cliques. A Johnson clique lies in one middle chamber or is a star above a common codimension-one face. In the latter case each column on these independent coordinates has at most two signed unit entries. In the former case all except possibly the unique roof chamber are singleton columns. These are the established easy integral column-basis cases, with no extra source assumption.

The connected-intersection hypothesis is important. Three rows which all lie in a single shared middle chamber admit exact examples in which their joint star has no full-rank unit, even though the entire original complex is a cone.
