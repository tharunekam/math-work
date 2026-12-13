# Smith invariant description of the divided-evaluation ladder

This gives an independent arithmetic description of the entire degree filtration in dyadic_annihilator_ladder.md; it is elementary Smith normal form, not a claim of external novelty.

For a symmetric integer N by N matrix A, form the integer matrix C with N columns vec(I),vec(A),...,vec(A^(N-1)), where vec can retain only the upper triangle. For a general nonsymmetric matrix retain all entries. Cayley-Hamilton over Z shows that the column lattice L=im_Z C consists of all vec(f(A)), f in Z[X]. Let d_1,...,d_s be its positive nonzero Smith invariants, in divisibility order. In the symmetric case s is the number of distinct eigenvalues. The argument works for any prime p, not just 2.

The divided-evaluation space is exactly

    V_j(p)= {y mod p : y in Z^M and p^j y in L},

where M is the number of retained coordinates. Choose unimodular row and column transformations putting C into Smith form. The row transformation induces an invertible binary (or F_p) map and preserves divisibility by p^j. In Smith coordinates, for i<=s the condition is d_i | p^j y_i, equivalent to (d_i/gcd(d_i,p^j)) | y_i; for i>s, y_i=0. The coordinate can vary arbitrarily modulo p exactly when v_p(d_i)<=j, and is otherwise zero modulo p. Thus

    dim_Fp V_j(p) = #{i : v_p(d_i)<=j}.

The preceding divided-evaluation induction works word-for-word with p in place of 2, replacing subtraction of a basis representative by subtraction of the corresponding integer representative of the F_p coefficient. Hence the least degree of a monic annihilator modulo p^k is

    b_k(p) = #{i : v_p(d_i)<k}.

This identifies precisely when the modular degree reaches s: k>max_i v_p(d_i). It also shows that an increase b_(k+1)-b_k is the number of Smith valuations equal to k. A plateau is not in general evidence of stabilization. For any graph with nonprincipal spectrum restricted to the remaining six-root families, seven valuations below k suffice for a rigorous rejection, and a small set of rows with such Smith invariants suffices without constructing a full rational characteristic polynomial. The degree-six principal-factor budget can be applied to the polynomial generator obtained from the actual ladder, beyond this invariant-factor count.

For the actual d=3,N=10 nearest-band witness Iu?gqWcCg, the seven Smith invariants of C are (1,1,1,1,2,4,4). A seven-row minor on upper-triangular row indices (1,3,53,34,15,40,46), columns 0..6, with row indices in lexicographic order starting at zero, has determinant -32 and the same Smith invariants. Thus its largest 2-adic valuation is 2, proving the mod-eight obstruction independently of the four-row witness. Odd prime rank already gives degree seven for this particular graph; no strict separation from odd-prime tests is claimed.

A genuine C4-free plateau example is graph6 ECd_, with Smith invariants (1,1,1,1,4) and ladder (4,4,5,5,5). It demonstrates why an unchanged degree after one lift is not a sound stopping rule.

Independent Smith audit: the same 206 C4-free graph controls as the dyadic audit, not additional independent graphs; 1030 exact Smith filtration comparisons and 618 independent modular Gaussian ranks at primes 3,5,7. Nine graph executions have a nonfinal dyadic plateau. Two executions were byte-identical. Source SHA256 94824c651af8759f4df010710e69d6404394e69e029b2821bbaa37f23f590240; output SHA256 906fc8c11ff4c9a3649577619c9396fe5b1385952f2ba1b77f148fc773385573. This mathematical proof is not an end-to-end Lean formalization of Smith normal form or the Ramsey root.
