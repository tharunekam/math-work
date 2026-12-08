# Unique diameter with four unit spokes at each end

Normalize the second-largest length to one. Suppose the unique diameter CU has length D>√2 and the unit distance occurs more than n times. Use the saturation, hidden-spoke and mixed-edge lemmas in unique-leaf-third-distance.md and two-leaf-all-orders.md (784703022600251683d900d74819338796ba6398). The only remaining degree case in those reductions is four unit neighbors at each diameter endpoint, at even order. The budget below handles this case at every parity.

At C remove C and the two strictly intermediate unit neighbors F_C. The resulting K_C has diameter one and every point of K_C is a diameter endpoint. The two hidden points have only C as a unit neighbor in the original configuration. The analogous statement at U gives F_U and K_U. The two hidden sets are disjoint. Put S=A minus C,U,F_C,F_U and s=|S|=n−6. Then K_C=S∪F_U∪{U} and K_U=S∪F_C∪{C}.

Let e be the third-largest distance. Each F has no internal e-edge by the short-lower-arc lemma. Neither C–F_C nor U–F_U can contribute at e. Write z for the number of e-edges inside S, a and b for F_C–S and F_U–S, l for F_C–F_U, u and v for U–F_C and C–F_U, and h and k for C–S and U–S. This lists each possible e-edge exactly once.

The mixed-edge lemma at C bounds a+l by 2 and a+l+u by 3. At U it bounds b+l by 2 and b+l+v by 3. The two-spoke bounds at U and C give k+u≤2 and h+v≤2 respectively. Every point of S has degree ≤2 in the e-graph on K_C. Summing these degrees gives 2z+b+k≤2s. The same count on K_U gives 2z+a+h≤2s.

These eight inequalities give z+a+b+l+u+v+h+k≤s+6=n. One can see the only tight cases by considering z=s or s−1. For z≤s−2 the two mixed nonleaf bounds and the spoke bounds give the result. For z=s both core inequalities force a=b=h=k=0. For z=s−1, a sum above s+6 would require l=0, a=b=2 and k+u=h+v=2. The core inequalities force h=k=0, which violates the two total mixed bounds. The Lean theorem Erdos132.TwoSidedSpokes.four_spokes_count checks the integer implication independently.

Together with the referenced circle and large-spoke cases this proves the ordinary unique-diameter statement whenever D>√2, using the separate D≥√3 result for that range. The degree budget alone is the formalized component here. The unrestricted Erdős 132 theorem remains open.
