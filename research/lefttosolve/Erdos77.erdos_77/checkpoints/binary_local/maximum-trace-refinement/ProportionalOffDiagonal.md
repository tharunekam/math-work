# Proportional off-diagonal distances at a large diagonal Ramsey step

Write (D=R(k,k)-1) and (B_r=R(k-r,k+1)-1). The new source states two finite implications for every integer (k≥256) and every positive integer (r).

* If (224r≤k) and (R(k+1,k+1)≥4R(k,k)), then (D≤3^r B_r).
* If (416r≤k) and (R(k+1,k+1)≥3R(k,k)), then (D≤4^r B_r).

The graph input is the full incidence inequality for an actual critical graph. Its clique budget permits (m≤k/32+1) pins. For the first implication use (m=7r,d=3r), and for the second use (m=13r,d=4r). Write (N=⌊(R(k+1,k+1)-2)/2⌋-m). Both choices satisfy (D≤N) and (mD≤N(m-d)). Subtract the common binomial cost to get (N {d\choose r}≤{m\choose r}B_r). The factors ((m-i)/(d-i)) are at most 3 or 4 respectively for (0≤i<r); the binomial coefficient being cancelled is positive. This allows the displacement to grow linearly with the diagonal index, while the earlier fixed-displacement statement allowed an unspecified threshold depending on the displacement.

This is a candidate Lean source for strict kernel checking. The root limit and its value remain open.
