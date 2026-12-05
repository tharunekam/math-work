# The 15-, 16-, and 17-vertex cases

Let G be a finite simple four-regular graph with neither a four-cycle nor an eight-cycle. Triangles meeting in two vertices would give a four-cycle. Write t(x) for the number of triangles containing a vertex x, so t(x) is 0, 1, or 2. Apart from backtracking, the 12 walks of length two from x have distinct endpoints (two paths to the same endpoint give a square). Exactly 2t(x) of these endpoints are neighbors of x. Its radius-two ball thus has size 17 − 2t(x). In particular t(x) ≥ 1 when the order n is 15 or 16.

## Edges outside triangles

First suppose every vertex belongs to a triangle. Let s be the number belonging to exactly one. The edges outside triangles form a simple 2-regular graph on these s vertices. They number s. If s is positive it is at least five: a three-cycle would itself be a triangle, and G has no four-cycle. Call each of the s vertices private to its unique triangle.

Let K have the triangles as vertices, joined when they intersect. It is simple. Its T = (2n − s)/3 vertices have degree at most three, and its E = n − s edges correspond exactly to the vertices of G in two triangles.

A shortest cycle of length g in K is chordless. Following the intersection vertices around it gives a g-cycle in G. In each visited triangle the third vertex can be inserted or omitted independently. It is distinct from all other used vertices: a repeated unused vertex would give a chord or a second intersection of two neighboring triangles. Thus G has cycles of every length from g to 2g. For g = 3 or 4 this includes 4, and for 5 ≤ g ≤ 8 it includes 8. Hence every cycle of K has length at least nine.

An edge outside triangles connects private vertices u,v in different triangles A,B. An unordered pair A,B supports at most one such edge. If two cross edges share an endpoint they themselves lie in a triangle. If they are disjoint, their endpoints inside A and inside B are adjacent, giving a square.

If A,B are in one component, take a shortest path of length d in K. Traversing each of its d+1 triangles from u to v gives a path in G of length d+1. In any visited triangle one can instead use the two-edge route via its third vertex. All extra vertices are distinct from each other and from the other path vertices: nonconsecutive triangles in a shortest path are disjoint, and consecutive triangles meet only at their listed intersection. Thus the additional edge uv yields cycles of every length between d+2 and 2d+3. When d=1 the direct route gives a triangle through uv. When d=2 it gives a square. For 3 ≤ d ≤ 6 the interval contains eight. Therefore every edge outside triangles joins different components of K or triangles at distance at least seven.

Here is a second restriction for two separate components. Suppose chosen cross edges connect A to B and C to D, where A,C are distinct in one component, and B,D are distinct in another. For distances i = dist(A,C) and j = dist(B,D), the two private-to-private triangle paths can be varied independently. Together with the cross edges they give each cycle length from i+j+4 to 2(i+j)+6. In particular i+j ≤ 4 forces an eight-cycle. For adjacent pairs A,C and B,D, a path of length three inside each component is already sufficient.

## Order 15

The incidence count gives s a multiple of three. The case s=0 is excluded by the cubic line-graph argument in all_edges_in_triangles.md, and a positive s is at least five. If s=6 then K would have eight vertices and nine edges, forcing a cycle shorter than nine.

- For s=9, K has seven vertices and six edges and is a tree. Its diameter is at most six, so no outside edge is possible.
- For s=12, K has six vertices and three edges. It is a forest. All outside edges must join separate components. Out of the 15 triangle pairs, at least the three edges of K are unavailable. All 12 other pairs must be used. Two incident K edges would also make their endpoints at distance two, which is unavailable. Hence K consists of three separate edges. Choose any two of these components. Both diagonally opposite cross pairs are used, contradicting the second restriction with i=j=1.
- For s=15 there are five triangles, with only ten pairs for the 15 outside edges.

## Order 16

Here s is 2 modulo 3. The value 2 cannot support the outside cycles. For s=5, K would have nine vertices and eleven edges. Any cycle would occupy all nine vertices, and any extra edge would be a chord giving a shorter cycle. For s=8, eight vertices and eight edges also force a short cycle.

- For s=11, K has seven vertices and five edges and is a forest with two components. Each outside edge crosses between them. A product of at least 11 with positive factors summing to seven requires sizes three and four. At least 11 of their 12 cross pairs are used. Choose an edge from each tree. Their four cross pairs contain both entries of at least one diagonal, contradicting the second restriction with i=j=1.
- For s=14, K has six vertices and two edges. Deleting the two adjacent triangle pairs already leaves only 13 eligible pairs.

## Order 17 with every vertex in a triangle

Here s is 1 modulo 3, and positive s is at least five. For s=7, nine vertices and ten edges force a cycle of length below nine by the same chord argument. For s=10, K is a tree on eight vertices. Two vertices at distance seven use all eight on their path, so the tree must be a path and there can be at most one eligible pair. For s=16 there are six triangles and just 15 unordered pairs before any exclusion.

For s=13, K is a seven-vertex forest with four edges, so has three components. Their sizes, up to order, are (5,1,1), (4,2,1), (3,3,1), or (3,2,2). In the first case there are only eleven cross pairs. In each other case the two diameters of any pair of components sum to at most four. If two occupied cross pairs use different triangles on both sides, the second restriction forces an eight-cycle. A collection of pairs with every two sharing an endpoint lies in one row or one column of the rectangular array of possibilities, so its size is at most the larger component size. Summing these bounds over the component pairs gives at most 10, 9, or 8, respectively, below 13.

## Order 17 with a vertex in no triangles

Choose such a vertex v. Its radius-two ball covers all 17 vertices. Its four independent neighbors each have three other neighbors, in four disjoint groups of size three. Each of the twelve group members has exactly one neighbor among the four parents. The subgraph L that they induce is three-regular. Every vertex of L has at most one neighbor in each group, as two would form a square with their parent.

There exist two nonadjacent neighbors b,d of some c in L: otherwise c and its three neighbors would give a complete graph on four vertices and hence a square. Choose any neighbor a of b other than c. It differs from d, and cannot be adjacent to d, since that would give the square a,b,c,d. The two neighbors of d other than c therefore both extend a,b,c,d to a simple path of length four. They belong to distinct groups. At least one is in a different group from a. That path, its two distinct parents, and v give an eight-cycle.

This proves the three stated orders mathematically. The argument is independent of the full 13–20 enumeration. The published checker receipts track the Lean work separately.
