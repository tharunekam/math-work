# Reduction of the one-one, five-four, six-five histogram

Assume a twelve-vertex E127/H3 system with three disjoint holes, signed degree 31 at every vertex and all signed pair codegrees q at most six. Every row has size at most five. Supported vertices have incident fork count 22 and isolates have count 24.

Consider the histogram with one degree-one vertex e, five degree-four vertices Q and six degree-five vertices P. Write t for the number of isolated vertices in Q and i for the indicator that e is isolated. The number of isolated vertices in P is 3−t−i.

For a vertex v, let b(v) and a(v) count incoming arcs from Q and P. The degree-one row contributes no forks. Hence
C(d(v),2)+3b(v)+4a(v)=22 or 24,
according as v is supported or isolated.

## Incoming counts

For supported degree-four vertices, the possible (b,a) pairs are (0,4) and (4,1). For isolated degree-four vertices, the only pair is (2,3).

For supported degree-five vertices, the possible pairs are (0,3) and (4,0). For isolated degree-five vertices, the only pair is (2,2).

For supported e, the pair is (2,4). For isolated e, it is (0,6) or (4,3).

A degree-four vertex with b=4 receives from every other Q vertex. At most one such vertex exists, since two would form opposite arcs. Let epsilon be its count, which is zero or one. The remaining 5−t−epsilon supported Q vertices have b=0. Call them Q-zero vertices.

If a Q-zero vertex z and an isolated Q vertex x had no arc z→x, then x→z would also be absent because b(z)=0. Their common predecessors in Q are absent and the degree-one source cannot be a common predecessor. Their common P predecessors number at most a(x)=3. The pair meets an isolate, so it requires at least four incident forks. This contradiction proves z→x.

Thus, whenever t is positive, the number 5−t−epsilon of Q-zero vertices is at most two, the Q indegree of an isolated Q vertex.

Let u be the number of supported P vertices having b=4. Summing the twenty arcs sourced in Q gives
20=2t+4epsilon+4u+2(3−t−i)+b(e).
When e is supported, this yields epsilon+u=3. When e is isolated, it yields epsilon+u=4 for b(e)=0 and epsilon+u=3 for b(e)=4.

## Excluded values of t

If t=0, there are at least four Q-zero vertices. Their mutual pairs are blank, contradicting the established absence of a blank four-set.

If t=1, the inequality 5−t−epsilon≤2 would require epsilon≥2, which is impossible.

If t=3 and epsilon=0, the two Q-zero vertices send to all three isolated Q vertices. These already supply both Q incoming arcs at each isolate. Thus the isolated Q vertices have no outgoing Q arcs. Here e and all P vertices are supported, and u=3. An isolated Q row must send its four arcs to the three supported P vertices with b=4 and to e. All three such rows therefore send to e, contradicting b(e)=2.

If t=3 and epsilon=1, the Q vertex with b=4 has no outgoing Q arc. Again e and all P vertices are supported, and now u=2. Its possible destinations outside Q are only these two P vertices and e. Three destinations cannot supply its row size four.

The only remaining possibility is t=2 and epsilon=1.

## The degree-one vertex is supported

Suppose t=2 and e is isolated. Then every P vertex is supported. The Q vertex with b=4 has no outgoing Q arc.

If b(e)=0, there are u=3 possible P destinations and e is unavailable. If b(e)=4, there are u=2 possible P destinations and e is available. In either case there are only three destinations for a row of size four. Therefore e is supported and exactly one P vertex is isolated.

Now u=2. Label the Q-zero vertices 0 and 1, the isolated Q vertices 2 and 3, and the supported Q vertex with b=4 as 4. Label e as 5. Label the two supported P vertices with b=4 as 6 and 7, the isolated P vertex as 8 and the remaining supported P vertices as 9,10,11.

Inside Q, both 0 and 1 send to 2,3,4. Vertices 2 and 3 send to 4 and cannot send to each other, since their Q indegree two is already supplied by 0 and 1. Vertex 4 sends to no Q vertex.

Vertex 4 needs four destinations outside Q. The only possible destinations are 5,6,7,8, so it sends to all four.

Each of vertices 6 and 7 requires four Q predecessors. The three vertices 2,3,4 can supply at most three of these. Each therefore needs one of the remaining outgoing arcs of 0 and 1. Those are the only two such arcs, so after exchanging 6 and 7 if necessary, 0 sends to 6 and 1 sends to 7. Both 2 and 3 must send to both 6 and 7.

Each of 2 and 3 now has one remaining destination. Vertices 5 and 8 each require one Q predecessor in addition to 4. After exchanging 2 and 3, these final destinations are 8 from 2 and 5 from 3.

## Exact remaining rows and incoming requirements

The five degree-four rows are

- 0 sends to 2,3,4,6.
- 1 sends to 2,3,4,7.
- 2 sends to 4,6,7,8.
- 3 sends to 4,5,6,7.
- 4 sends to 5,6,7,8.

The required numbers of incoming arcs from P, in vertex order 0 through 11, are
[4,4,3,3,1,4,0,0,2,3,3,3].

In particular no P vertex sends to 6 or 7. The isolated vertices are exactly 2,3,8. The supported set is {0,1,4,5,6,7,9,10,11}. These data are the complete remaining case and retain every possibility up to the stated label exchanges.
