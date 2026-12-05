# Independent check of iteration over prime bands

Use the notation of `short-prime-window-lower-review.md`, and let $f_t(h)=\nu_{h^{-t}}(I)/(D(B-A)h)$. Fix a finite partition $b=s_0<s_1<\dots<s_J=a$ with $b>1/2$. Let $E_i$ denote the event, under the prefix with cutoff $h^{-s_i}$, that $S_{h^{-s_i}}\in I$ and band $i$ contains at least one selected prime. Let $W_{s,t}$ be the probability that no prime in $(h^{-s},h^{-t}]$ is selected.

Classifying configurations by their highest nonempty band gives the exact identity
\[
\nu_{h^{-a}}(I)=W_{b,a}\nu_{h^{-b}}(I)+
 \sum_{i=1}^J W_{s_i,a}\Pr(E_i).
\]
The factors $W_{s_i,a}$ follow from independence of the higher prime bits. The single-band proof gives
\[
 \limsup_{h\downarrow0}\frac{\Pr(E_i)}{D(B-A)h}
 \le\log\frac{2s_i-1}{2s_{i-1}-1}.
\]
Only the tangent of the full law at coarse scales enters this estimate; no microscopic tangent for the intermediate prefix is needed. Using $W_{s,t}\to s/t$ for this fixed partition and $f_a\to1$ gives
\[
 b\liminf f_b\ge a-\sum_{i=1}^J s_i\log\frac{2s_i-1}{2s_{i-1}-1}.
\]
As the mesh goes to zero, the sum tends to $\int_b^a 2s/(2s-1)\,ds=a-b+\frac12\log((2a-1)/(2b-1))$. Thus $\liminf f_b\ge1-\log((2a-1)/(2b-1))/(2b)$. The upper bound remains $\limsup f_b\le a/b$. At $a=30/43$ and $b=17/30$, $\log(255/86)<\log3<17/15=2b$, giving a strictly positive lower bound. For example, the first five terms of the exponential series give $e^{17/15}>3$.
