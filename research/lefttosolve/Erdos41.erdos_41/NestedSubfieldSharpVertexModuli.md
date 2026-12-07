# Sharp intermediate vertex moduli from nested subfields

Fix \(h\ge2,\ b=\lfloor h/2\rfloor\), and a degree chain \(1=d_0\mid d_1\mid\cdots\mid d_s=k\). There are arbitrarily large ordinary integer \(B_h\) rows with \(n\) sites, diameter \(X\asymp_{h,k} n^h\), and simultaneously
\[
 M_i\asymp_{h,k} n^{h-bd_i/k},\qquad
 \#\{\text{sites in nonsingleton fibres modulo }M_i\}\gg_{h,k} n^{d_i/k}.
\]
Each bound attains the order of the universal estimate \(O_h((X/M_i)^{1/b})\) proved in *SharpAllOrderVertexModuli.md*.

Choose a large prime \(p>h+1\), put \(Q=p^k\), and take the nested subfields \(E_i=\mathbb F_{p^{d_i}}\) in \(K=\mathbb F_Q\). Choose an \(\mathbb F_p\)-basis beginning with 1 whose first \(d_i\) vectors span \(E_i\), and let \(\ell\) be the coordinate along 1. For even \(h\) take all parameters of \(K\). For odd \(h\) take the parameters \(y\) for which the least representative of \(\ell(y)\) is within \(p/(4h)\) of \(p/2\). The parameter set is symmetric under negation, contains \(\asymp_h Q\) sites, and contains \(\asymp_h p^{d_i}\) in each \(E_i\) by surjectivity of \(\ell\) on that subfield. In the odd case an \(h\)-term sum of first parameters is nonzero because the corresponding sum of representatives is within \(p/4\) of \(hp/2\).

Use field degrees \(1,\ldots,h\) if \(h\) is even and \(1,\ldots,h-1,h+1\) if it is odd. These power sums identify each unordered \(h\)-tuple with repeats: in the odd case Newton's identity gives coefficient \((-1)^{h-1}(h+1)e_1\) on the last unknown elementary coefficient \(e_h\) in \(p_{h+1}\), and \(e_1\ne0\) by the preceding paragraph. Each moment provides \(k\) integer digits from the least representatives of its basis coordinates. Use radix \(B=2hp\). Put the digits of all even moments in the low slots. Then append the odd-moment digits in decreasing order of basis index, using any fixed order within each index. Exactly the highest \(bd_i\) slots then correspond to odd coordinates indexed \(1,\ldots,d_i\). Integer \(h\)-term sums have no carries, so the field uniqueness makes the row ordinary \(B_h\). Its diameter is \(O_{h,k}(Q^h)\), and the matching lower bound follows by counting its \(\binom{n+h-1}{h}\) distinct \(h\)-sums.

Every nonzero chosen \(y\in E_i\) and its opposite determine distinct vertices by the degree-one coordinate. Their even moments coincide. Their odd moments lie in \(E_i\), so all odd coordinates with index greater than \(d_i\) vanish. Therefore the vertices agree in their lowest \(hk-bd_i\) digits. Taking \(M_i=B^{hk-bd_i}\) proves all the claims on the same row. For a single specified level the modulus can instead be any comparable integer larger than the \(h\)-fold lower string sum, by placing the entire upper block at that coefficient.

For \(h\ge4\), proper subfields here give critical-diameter examples beyond the principal alias threshold \(n^{\lceil h/2\rceil}\). The earlier *SubfieldMomentResidues.md* concerns physical and profinite limit profiles for fixed residue moduli.
