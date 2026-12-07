# Mandatory E404/A101 deletions at eighteen vertices

Assume an eighteen-point directed template has E=484 ordinary triples and A=114 arcs. Write H for missing triples without a fork, and u_i=d_i−6 for outdegree deviations. Then Σu_i=6 and Σu_i²=58−2H. The order-seventeen signed cap E−H≤383 averages to 459 at order eighteen, so H is 25 or 26. At H=25 the deviations are either seven +1, ten zeros and one −1, or four +1, thirteen zeros and one +2. At H=26 they are six +1 and twelve zeros.

Let b_i count incident blank pairs, h_i incident holes, and D_i ordinary degree. Every single deletion has 97+b_i≥97 arcs. The seventeen-point cap at E405 is 96 arcs, so g_i=D_i−80≥0 and Σg_i=12. The signed cap on this deletion gives s_i=H−21+g_i−h_i≥0. Their totals are 9 at H25 and 24 at H26. The ordinary nineteen-point cap 574 applied to a clone gives 570+g_i+u_i≤574. With Q_i=u_i(u_i+1)/2, the signed incoming-neighbour weight is

    w_i=5b_i−14−Q_i−h_i−g_i.

This follows by counting incident forks as C(d_i,2)+Σ_{v→i}(d_v−1). Each w_i is at least −1 as only a single −1 can occur in the entire diagram. Since Q_i≥0, this gives b_i≥3. Also Q_i plus the incoming signed sum is bounded by ΣQ=32−H, giving 5b_i≤25+2g_i−s_i and b_i≤7.

In the H25 cases let x_i indicate an incoming arc from the singleton exceptional vertex (zero at the exceptional vertex itself). At H26 take x_i=0. Let p_i,q_i count incoming arcs from the +1 and zero groups. The incoming count is 11−b_i−u_i, and w_i=p_i+e x_i where e is the exceptional deviation. When no exceptional point exists take e=0. Each point of the +1 group supplies seven arcs, each zero supplies six, and the exceptional point supplies 6+e. There are 39 blank pairs, hence Σb_i=78.

The seventeen-point uniform score bound requires 2(404−g_i)+97+b_i≤909. To force a deletion of score 909, the finite integer test sums rational lower bounds for the number of vertices with g_i=0, b_i=4, and s_i≤1 at H25 or s_i≤2 at H26. Its columns record the three group indicators, g_i,s_i,b_i,p_i,q_i,x_i. At H26 append p_i at a +1 point or zero otherwise. This final row sums to at most fifteen, since it counts the internal arcs on six +1 points. Its only multiplier is negative. The three explicit integer multiplier vectors are checked on every admissible column and on the known total. They give lower bounds 3/2, 3/2 and 1/4 respectively.

Thus each H25 candidate has at least two deletions with E404/A101 and H21 or H22. Each H26 candidate has at least one with E404/A101 and H21, H22 or H23. Deleting i lowers the outdegree of exactly its incoming neighbours. The resulting signed deviations at order seventeen belong to only seven multisets, comprising three at H21, three at H22 and one at H23. Run `python3 first-reduction.py` for the exact integer certificate and all multisets. The remaining seventeen-point cases and the eighteen-point endpoint are open.
