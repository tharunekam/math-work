# Exact cut rows for shared sum and difference pairs

For an indicator vector $x_0,\ldots,x_N$, attach one edge to each strict pair $a<b$. Its left vertex is $s=a+b$ and its right vertex is $h=b-a$. Its weight is $y_{ab}=x_ax_b$. The ordered sum count $r_s$ and the positive-difference count $d_h$ give the exact vertex degrees

$$
S_s=\frac{r_s-[s\text{ even}]x_{s/2}}2
 =\sum_{a<b,\ a+b=s}y_{ab},\qquad
d_h=\sum_{a<b,\ b-a=h}y_{ab}.
$$

Choose any set $U$ of sum vertices and any set $V$ of difference vertices. Write $E_+$ for edges with $s\in U,h\notin V$ and $E_-$ for edges with $s\notin U,h\in V$. Every edge inside both sets cancels. Thus

$$
S(U)-d(V)=\sum_{e\in E_+}y_e-\sum_{e\in E_-}y_e.
$$

For each $e=(a,b)\in E_+$, choose either $u_e=x_a$ or $u_e=x_b$. For each $e\in E_-$ choose either $l_e=0$ or $l_e=x_a+x_b-1$. Since $l_e\le y_e\le u_e$, an exact integer row is $2S(U)-2d(V)\le2\sum_{E_+}u_e-2\sum_{E_-}l_e$. It remains valid for every actual set for every choice of the three masks. This includes masks found using floating-point calculations.

## Finding a violated row

At a fractional candidate, choose $u_e=\min(x_a,x_b)$ and $l_e=\max(0,x_a+x_b-1)$. To maximize violation over all $U,V$, give the sum vertex $s$ weight $S_s-\sum_{e\ni s} l_e$ and the difference vertex $h$ weight $-d_h+\sum_{e\ni h}l_e$. Draw a directed edge of capacity $u_e-l_e$ from the sum vertex to the difference vertex. Add an arc from the source to a vertex of positive weight, or an arc to the sink for a vertex of negative weight, with capacity the absolute weight. Apart from a constant, the weight of a cut is the negative of the desired violation. A single minimum cut therefore maximizes the violation. Source-reachable vertices of a residual maximum-flow graph decode the two vertex masks. The implementation rounds capacities solely to find candidate masks and reevaluates the resulting row at the original point before reporting it.

This tests consistency between the sum and difference degrees of the same strict pairs. It implements the network projection of an edge-variable LP with all the stated individual bounds. The pair LP can admit fractional edge assignments that do not come from a joint distribution on actual sets.

`flow_cut.py` implements separation and exact integer coefficient decoding. `verify_flow.py` independently enumerates cuts for the smallest examples and checks the resulting inequalities against all subsets of several small intervals. Its output is `flow-validation.json`. These checks validate the new row family; they do not by themselves exclude any particular set size.
