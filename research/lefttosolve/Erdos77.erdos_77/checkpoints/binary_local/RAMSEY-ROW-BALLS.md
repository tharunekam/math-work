# Hamming balls in graphs avoiding red and blue cliques

For a graph on N vertices, compare the adjacency rows of distinct vertices v and y only at vertices other than v and y. Let d(v,y) count these disagreements. Suppose the graph avoids a red K_k and a blue K_l, with k,l≥3. Put m=max(k−2,l−2).

Fix a vertex v and radius D. Among the other vertices at distance at most D, let u be the number of red neighbors of v and w the number of blue neighbors. Let h count missing red edges within the first class, and j count missing blue edges within the second. Every cross pair produces one disagreement, at exactly one of its two endpoints. Each missing edge inside either class produces two. Restricting the disagreement budget to the ball gives

    2h + 2j + uw ≤ D(u+w).

The red graph on the first class has clique number at most k−2: a larger red clique joins v to reach the forbidden size. The blue graph on the second similarly has clique number at most l−2. Turán's bound in missing-edge form gives

    u² ≤ (k−2)(2h+u),     w² ≤ (l−2)(2j+w).

For m≥2, adding these inequalities and 2uw≤muw proves (u+w)²≤m(D+1)(u+w). Thus the ball, including its center, has order at most **1+m(D+1)**. A maximal greedy packing therefore supplies at least N/[1+m(D+1)] vertices whose external adjacency rows are pairwise farther than D.

For k=l=3 the analogous estimate is 3(u+w)≤4(D+1), using 2uw≤u²+w². A five-cycle attains equality at D=2. For k=l=m+2, m≥2, the principal coefficient is sharp at every radius 0≤D≤m. Take a red universal center together with a complete red m-partite graph on equal parts of size D+1. The maximum red clique has size m+1 and the maximum blue clique has size D+1. Every other row differs from the center on precisely the D remaining vertices in its part.

The deterministic native-ECMAScript experiment exhausts all 33,868 labeled simple graphs on at most six vertices, including empty and singleton graphs. At each anchor and radius, it independently checks the two Turán bounds, the charging inequality and the resulting ball bound. It checked 1,004,341 anchor/radius cases, with 1,690 positive equalities and a five-cycle equality. The arithmetic, native graph application and final arbitrary-ambient graph bridge are staged for strict native Lean checks; the numerical census is independently complete. The Erdős 77 root convergence question remains open.
