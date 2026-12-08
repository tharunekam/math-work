# Excluding quotient degree 18

In the two-exterior setting of TwoExteriorRankBound.md, the \(4p\) vertices in the selected leave squares have two exterior host neighbors apiece. The resulting \(4p\) unordered pairs of exterior vertices are distinct, since equality for two different core vertices makes a four-cycle. These pairs already have their unique possible common neighbor in the core. Consequently exterior degrees \(t_w\) satisfy the stronger two-walk bound
\[
 \sum_{w\in X}t_w(t_w-1)\le s(s-1)-8p.
\]
Using \(\sum t_w\ge(q+1)(s-2q-2)\) and Cauchy yields
\[
 \max(0,2(q+1)(s-2q-2)-s)^2+32ps\le s^2(4s-3).
\]
For the case where the maximum is zero, \(8p\le s(s-1)\) already implies this inequality.

At \(q=18\), the quotient walk bounds give \(86\le p\le172\), and the boundary argument gives \(s\le117\). Inserting \(p=86\) into the left of the preceding inequality and checking \(s=0,\ldots,117\) gives \(s\le64\). Then the column-sum estimate \(343s\le4(s-4)p\), or its weaker version with \(s\) replaced by 64, gives \(p\ge92\). Using \(p=92\) in the exterior inequality gives \(s\le63\). For \(92\le p\le172\) the nonprincipal constant-space trace bound forces \(r_0\ge26\): one has \((p-19)^2>25(25\cdot18+p-343)\). The alternating-space bound gives \(r_1\ge27\), because \(92^2>26(26\cdot22-3\cdot92)\). The zero-space trace gives \(r_2\ge10\). The joint rank is therefore at least \(1+26+27+10=64\), a contradiction.

Together with the large-degree and finite rank obstructions, this shows \(q\le16,\ D\le19\) for any such family. The finite endgame above is stated separately in LowRankEighteen.lean. It does not address existence at \(q=16\).
