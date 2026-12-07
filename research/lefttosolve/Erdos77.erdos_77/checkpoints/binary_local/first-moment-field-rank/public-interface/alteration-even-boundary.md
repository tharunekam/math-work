# Even boundary of Erdős’s alteration estimate

Let (R_k=R(k,k)). Erdős’s 1961 first-moment alteration proof constructs an avoiding graph with at least (m) vertices if some (n\ge m) satisfies
\[
2\binom nk\le(n-m)2^{\binom k2}.
\]
The W16 integer estimates give this sufficient condition at (m=k2^t) for every (2t+3\le k). At the next even value (k=2t+2), the condition fails for **every** starting size (n\ge k2^t). The assertion concerns the strength of this particular sufficient condition. The actual strict Ramsey lower bound (k 2^t<R_k) may still hold there.

Write (q=2^t, m=kq, E=\binom k2=(t+1)(k-1)). It suffices to prove (2\binom{m}{k-1}\ge 2^E=(2q)^{k-1}). Indeed, Pascal’s identity gives
\[
2\binom{n+1}k=2\binom nk+2\binom n{k-1}\ge 2\binom nk+2^E\qquad(n\ge m).
\]
At (n=m) the right-hand side of the proposed alteration condition is zero, whereas (\binom mk>0). Induction on (n-m) proves the strict failure for every (n\ge m), including equality at the starting size.

For (t\ge3), first take (q=8). Write (k-1=8d+s) with (0\le s<8), and partition (8k) positions into (d) blocks of size 64 and one block of size (8(s+1)). Selecting exactly eight elements in each full block and (s) in the remainder gives
\[
2\binom{8k}{k-1}\ge \binom{64}{8}^d\,2\binom{8(s+1)}{s}
\ge 16^{8d+s}.
\]
The full-block inequality is (4,426,165,368=\binom{64}8\ge16^8=4,294,967,296). The eight remainder inequalities (2\binom{8(s+1)}s\ge16^s) are certified in the companion JSON using exact integer arithmetic. Doubling each position gives (\binom{2a}b\ge2^b\binom ab), by choosing (b) distinct original positions and one of the two copies of each. Applying the doubling inequality (t-3) times proves (2\binom{kq}{k-1}\ge(2q)^{k-1}). At (t=0,1,2) the inequalities are respectively (4\ge2, 112\ge64, 85008\ge32768).

The accompanying calculation checks only the finite constants. The uniform argument above uses Pascal’s identity, counting restricted subsets, and dyadic doubling. Its Lean verification is being developed.
