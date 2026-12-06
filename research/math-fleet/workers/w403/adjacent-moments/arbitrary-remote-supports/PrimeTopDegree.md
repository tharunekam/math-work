# A prime that bounds the exceptional degree

In a one-sided positive-velocity identity, write the ordinary velocities \(v_1\le\cdots\le v_k\), the exceptional velocities \(w_1\le\cdots\le w_j\), and \(u=v_1=w_1\). All actual marks are dyadics with positive integer exponents and each side has its own distinct exponents. The fixed bases \(C,B\) remain arbitrary.

Let \(p\) be an odd prime with \(p-1\le k\), \(p-3\le j\). If the subset of the \(p-1\) greatest ordinary velocities is unique by index (equivalently, there is a strict gap across its lower boundary or the subset is all of them), then
\[
 \sum_{i=k-p+2}^k v_i \ \le\ \sum_{i=j-p+4}^j w_i .
\]
Modulo \(p\), every ordinary coefficient with at least \(p\) movers vanishes. The unique top \((p-1)\)-subset contributes \((p-1)!\,W_p(C)\) times its dyadic product: this is a unit modulo \(p\), since \(W_p(C)\equiv1\). Every smaller subset has lower degree by positivity. On the exceptional side all terms with at least \(p-2\) movers vanish, proving the comparison. Subtracting from equal total velocity sums gives the reverse comparison between the two complementary initial sums.

This yields an elementary strengthening of [the seven-moving theorem](SevenMoving.md):
\[
          \boxed{k=7\quad\Longrightarrow\quad j\le13.}
\]
For \(j\ge8\), \(v_3((j+2)!)>v_3(7!)\), hence \(W_8(C)\equiv0\bmod3\). The constant identity \(W_1(C)=W_3(B)\equiv1\bmod3\) and the top-minus-smallest-degree identity show, as in the earlier proof, that the signed pair polynomial vanishes over \(\mathbb F_3\) and that the inverse dyadics in the ordinary minimum group sum to zero modulo 3. Here \(v_3((j+1)!)>v_3(6!)\) already at \(j=8\). The sum of the direct residues also vanishes, and the coefficient of the signed pair polynomial at twice the minimum gives the group's size divisible by 3. It is 3 or 6.

If the minimum group has size three, the four greatest ordinary velocities form a unique subset. Applying the comparison at prime 5 and subtracting from the common total shows \(3u\ge\sum_{i=1}^{j-2}w_i\ge(j-2)u\), impossible for \(j\ge8\). If the group has size six, the ordinary support has at most fourteen subset degrees, yielding \(j+1\le14\). This argument needs no finite coefficient solve. For \(8\le j\le13\), the [small subset-sum lemma](SevenMoving.md) says the common degree support must form a full arithmetic progression, since it has at most 14 elements and \(2j>14\). Normalize its step to one. The seven ordinary velocities are then exactly \(1,1,1,1,1,1,v\) with \(2\le v\le7\). Any other configuration is excluded throughout this range.

In general let the least ordinary velocity have multiplicity \(h\). If \(j>k-2\) and an odd prime \(p\) satisfies \(k-h+1\le p\le k+1\) and \(j\ge p-3\), then the degree of every ordinary selection of the top \(p-1\) velocities exceeds the exceptional modulo-\(p\) degree bound. All \(k-h\) nonminimal ordinary marks are compulsory in such a selection; choose \(r=p-1-(k-h)\) of the minimal ones. Thus their elementary weight sum \(e_r(2^{a_i}:v_i=u)\) must vanish modulo \(p\). In particular \(k-h+1\) cannot be an odd prime, since then \(r=0\). This applies even when the maximizing ordinary subset is not unique by index.

For \(j\ge16\) the allowed ordinary moving count is at least 31. If \(k<j+2\), the [dyadic endpoint condition](LogarithmicVelocityRank.md) forces \(k+1\) a power of two. The cases \(k<7\) are excluded, \(k=7\) violates the new result, and \(k=15\) has \(W_{16}(C)\equiv W_1(C)\equiv1\bmod3\) but \(v_3((j+2)!)>v_3(15!)\). The equality \(k=j+2\) is impossible by the same endpoint theorem. If \(k>j+2\) and \(k<31\), then \(j+3\) would be a power of two between 19 and 30, impossible.

These statements bound the moving counts in potential unbounded families, including those arising from the registered adjacent-support problem of @kamijyojapan. They do not apply to the cardinalities of isolated numerical solutions. The moment formulation and earlier triple work are due to @RoaringRagnar, @YizhiJiao and @jknollm. [Exact finite replay](verify-prime-top.cjs) · [Results](prime-top-check.json)
