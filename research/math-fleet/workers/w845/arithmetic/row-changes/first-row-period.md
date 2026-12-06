# Flat signed-partition products with a periodic first row

Consider F_k(X)=sum_{j>=0} e_{k,j}X^{kj}, with e_{k,0}=1 and all signs in {1,-1}, and C=prod_{k=1}^9 F_k. If all coefficients of C through degree 61 lie in {-1,0,1}, then e_{1,j+T}=sigma e_{1,j} cannot hold for all 0<=j<=61-T for any 1<=T<=26 and sigma=+1 or -1. The other eight rows are arbitrary. The offset X^9 in the registered statement makes the corresponding terminal degree 70.

Proof. Reduction mod 2 gives C mod 2=prod_{k=1}^9 (1-X^k)^(-1). This fixes which coefficients of C must vanish and which must be one of the two signs. Put Q=C/F_1. The log derivative U=XQ'/Q is the sum of XF_k'/F_k for 2<=k<=9. Each summand has support on multiples of k. Thus U_n=0 at every n coprime to 210. This identity also holds after reduction modulo p=1000003. With a_n=[X^n]F_1 and c_n=[X^n]C, compute q_0=1, u_0=0 and at each degree q_n=c_n−sum_{i=1}^n a_i q_{n−i}, u_n=n q_n−sum_{i=1}^{n−1}q_i u_{n−i} in Z/pZ. Enumerate all allowed c_n and signs a_n, imposing a_n=sigma a_{n−T} for n>=T. An actual finite signing projects to a surviving branch. Substitution X→−X preserves flatness and sends each e_{k,j} to (−1)^(kj)e_{k,j}; for the first row it changes phase to (−1)^T sigma and reverses its degree-one sign. Thus testing a_1=+1 and both phases covers every actual input.

The following exhaustive DFS uses only this coprime necessity. All 52 calls finish strictly under their 20,000,000 visit cap and return zero hits; the traversal requests horizon 139 but the last surviving degree across all 52 calls is 60. The finite conclusion therefore uses periodicity only through degree 61. Each intermediate unreduced sum in this run has magnitude below 141(p−1)^2<2^53, so modular operations in ECMAScript Number use exact integer arithmetic. No primality test or inversion of a residue is needed.

T | last surviving degree, positive phase | negative phase
--- | --- | ---
1 | 42 | -1
2 | 42 | 42
3 | 42 | 42
4 | 42 | 42
5 | 42 | 42
6 | 42 | 42
7 | 42 | 42
8 | 42 | 42
9 | 42 | 42
10 | 42 | 42
11 | 42 | 40
12 | 42 | 42
13 | 42 | 40
14 | 42 | 42
15 | 42 | 42
16 | 42 | 42
17 | 52 | 52
18 | 58 | 58
19 | 42 | 42
20 | 46 | 46
21 | 46 | 46
22 | 46 | 46
23 | 58 | 58
24 | 52 | 52
25 | 58 | 58
26 | 60 | 60

There were 97,605,228 calls counting the tested DFS nodes. To replay, save source b48b981c7a597adde7e1ae9a0caeb8528f0cfadd as quotient-period.js, and for T=1,...,26 and s in [1,-1] call require('./quotient-period.js').quotientPeriod({period:T,phase:s,N:139,initial:'+',cap:20000000}). Compare each counts array, visits, complete and hits with detached JSON a53a0dc62c8a960ee1a87170db8029a0c90f8761. A separate necessary-condition solver using differences of log derivatives and small raw-row ghost tables is 639d832a556de73b2c656ab468346cad10b03c77; the separate capped transcript is 8ccaf9dbed5e51de2092d1fa197b7f4a0326fe4d. The latter is supplementary and the first certificate is sufficient for the theorem. No unrestricted conclusion follows.
