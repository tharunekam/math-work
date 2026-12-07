# Fourteen-divisor avoidance on even inputs

For every even integer $n\ge1072$ and every choice of fourteen integers $d_i>1$, an eligible shift $h=F_s+F_t^2\le142131$ exists for which $n-h\ge3$ is odd and $d_i$ divides $n-h$ for no $i$. The maximum allowed shift and the starting even input are each sharp.

There are exactly 125 distinct eligible odd shifts through 142131. The complete congruence search returned no compatible fourteen-modulus cover of all 125 shifts after 316195 search states. The preceding 124 shifts admit the explicit fourteen distinct prime classes in the JSON certificate, found after 235841 states. Their simultaneous solution with even parity is $n\equiv7411785427342220172998\pmod{14940819057048199745430}$. The next possible shift, 142131, misses every one of those classes. The progression therefore defeats every smaller uniform shift bound arbitrarily far out.

For even $n$ with $1072\le n\le142132$, the separate finite checker considers only shifts with $h\le n-3$. The final failure is 1070. The certificate lists fourteen divisors covering every eligible positive odd residual at that input and also lists all successful even inputs below 1070. Beginning with 142134, all 125 shifts produce residuals of size at least three and the congruence obstruction applies directly. These are exact integer-search certificates. The companion Lean results concern seven- and eight-element pairwise-coprime packings.

The earlier two twelve-divisor upper bounds received an independent Python replay. The even bound of 20825 required 44524 search states, and the odd bound of 28826 required 24230. Both counts agree exactly with the C++ search.
