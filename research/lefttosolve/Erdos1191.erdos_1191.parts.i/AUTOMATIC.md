# Automatic Sidon sets have logarithmic counting functions

Fix a base \(b\ge2\). Let \(A\subseteq\mathbb N\) be Sidon and suppose a deterministic finite automaton with \(s\ge1\) states recognizes its positive elements from their canonical base-\(b\) digits, most significant first. Then every digit length \(n\ge s\) contains at most \((b-1)b^{s-1}\) members of \(A\). In particular \(A(x)=O_{b,s}(\log x)\), and its normalized count in Erdős 1191(i) tends to zero. Whether zero belongs to \(A\) has no effect on the statement.

## Proof

For a digit string \(u\), write \([u]\) for its base-\(b\) value. If \(x\) has length \(t\), concatenation gives \([ux]=[u]b^t+[x]\), including when \(x\) begins with zero.

Fix any canonical prefix \(u\) of length \(s\). Its automaton run visits \(s+1\) states counting the initial state. Two visits coincide, so write \(u=rlz\) with \(l\) a nonempty loop at the state after \(r\). The longer prefix \(v=rllz\) reaches the same final state as \(u\). Duplicating the loop preserves the first nonzero digit, even if \(r\) is empty. Thus \(v\) is canonical and \([u]\ne[v]\).

If distinct words \(x,y\) of a common length \(t\) were accepted continuations from that state, all four integers \([ux],[uy],[vx],[vy]\) would belong to \(A\). Their sums satisfy
\[
[ux]+[vy]=[uy]+[vx].
\]
The Sidon property forces \([ux]=[uy]\) or \([ux]=[vx]\). The first implies \([x]=[y]\), impossible for distinct words of the same length. The second implies \([u]=[v]\), since \(b^t>0\). Hence each length-\(s\) canonical prefix has at most one accepted continuation of any given length.

For \(n\ge s\), summing over the \((b-1)b^{s-1}\) possible length-\(s\) prefixes gives the claimed uniform bound. Summing over all digit lengths up to \(1+\lfloor\log_b x\rfloor\) proves the logarithmic estimate. The normalized count is therefore \(O((\log x)^{3/2}/\sqrt x)\). Powers of \(b\) give a Sidon example with logarithmic counting function, so this order is attained.

## Relation to earlier results

A language with boundedly many accepted words of each length is called *slender*. The argument above proves slenderness directly for canonical digit languages of Sidon sets and needs no classification of regular languages. Ilie, Rozenberg and Salomaa describe the established structural characterization of slender regular languages as finite unions of single-loop languages. No priority claim is made for the restricted Sidon theorem. [Discussion of slender languages](https://www.numdam.org/item/ITA_2000__34_1_77_0.pdf)

Slater studied graceful labelings of countably infinite graphs. For a complete graph, distinct absolute edge differences are the Sidon condition on the vertex labels; covering every positive edge difference gives a perfect difference set. The existence results alone do not bound how many vertex labels lie below \(x\). The automatic-language hypothesis supplies the uniform bound here. [Slater, *On k-graceful, countably infinite graphs*](https://doi.org/10.1016/0012-365X(86)90100-7)

For increasing labels, sums of consecutive gaps are positive differences of endpoints. Hegyvári, Pach and Tang study this equivalence and give a non-Sidon result for a class of quadratic generalized-polynomial sequences with controlled second differences. Their theorem concerns a different restriction from finite automaton recognition. [Hegyvári, Pach and Tang, Theorem 2.2](https://arxiv.org/abs/2611.30462)

The companion module `W69Automatic.lean` encodes the arithmetic collision in the four concatenated values. The finite automaton and asymptotic argument above are written mathematical proofs.
