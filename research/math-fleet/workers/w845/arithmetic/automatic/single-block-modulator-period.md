# A uniform period bound for one block-sign modulator

Choose a positive common multiple \(L\) of \(1,\ldots,9\), and fix nine blocks of \(L/w\) signs for the respective weights \(w\), each starting with \(+1\). Repeat eight blocks unchanged. In the remaining row allow the \(n\)-th block to be multiplied by an arbitrary common sign \(u_n\in\{-1,1\}\), with \(u_0=1\). This block-sign sequence is the only unknown.

**Theorem.** If some modulator makes the product flat, one that is eventually periodic does so with period in blocks at most \(N=6^8=1,679,616\). This is independent of \(L\) and of the nine chosen blocks. A signing flat through all residue positions of block index \(N+8\), counting the initial block as index zero, already suffices. An existing finite prefix of a successful modulator can be preserved by starting the repetition argument immediately after it.

Put \(z=X^L\), let \(P(X)\) be the product of the nine one-block polynomials, and write \(P(X)=\sum_{s=0}^{L-1}X^s p_s(z)\). Since \(\deg P=9L-45<9L\), every \(p_s\) has degree at most eight. Let \(U(z)=\sum_{n\ge0}u_n z^n\). The product in residue \(s\) is \(p_s(z)U(z)/(1-z)^8\).

Write \(v_n=[z^n]U(z)/(1-z)^8\), with zeros at negative indices, and \(x_n=(v_{n-1},\ldots,v_{n-8})^{\mathsf T}\). The identity \((1-z)^8\sum v_nz^n=U\) gives integer matrices and rows, fixed across block indices, such that
\[
             x_{n+1}=Ax_n+bu_n,\qquad
             y_{s,n}=c_sx_n+p_s(0)u_n .
\]
Here \(y_{s,n}\) is the requested coefficient at degree \(Ln+s\). Explicitly, if \(d_i=(-1)^i\binom8i\) then \(v_n=u_n-\sum_{i=1}^8d_iv_{n-i}\), and \(c_{s,i}=[z^i]p_s-p_s(0)d_i\).

Take the rational row span of \(c_sA^t\) over all \(s\) and \(t\ge0\). Cayley–Hamilton shows that \(0\le t\le7\) suffices. Choose \(r\le8\) independent rows from this list. Two states are equivalent if these \(r\) evaluations agree. For any common next input they therefore have the same residue outputs, and their next states are again equivalent, since this row space is stable under multiplication by \(A\).

Along any trajectory which is flat for blocks \(n,\ldots,n+7\), record its eight input signs on these blocks and the \(r\) outputs \(y_{s,n+t}\) corresponding to the selected rows. The known inputs give the entire input contribution to each recorded output, leaving precisely \(c_sA^t x_n\). There are at most \(2^8 3^r\le6^8\) possible such records and consequently at most that many equivalent-state classes on any collection of these successful block positions. The recording is used to count classes, and need not be the same when revisiting a class.

With the initial input \(u_0=1\) retained, consider the \(N+1\) positions \(1,\ldots,N+1\). They have the required eight-block lookahead if the last tested block is \(N+8\). Two have equivalent states. Repeating the intervening input word sends that class to itself and reproduces its valid outputs at every repetition. The length is at most \(N\). If an initial word is prescribed, use the same argument on \(N+1\) positions starting immediately after its end.

The single-modulator condition matters here because there are eight input bits in the recorded lookahead, regardless of \(L\). The theorem supplies a finite exact search for each fixed tuple of blocks. It does not assert that any nine blocks pass.
