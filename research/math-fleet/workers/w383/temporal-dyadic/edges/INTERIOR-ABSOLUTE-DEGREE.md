# Absolute degree on the true orbit after removing its boundary words

Fix a dyadic block $N=2^k$ and $m$ high binary directions. Write $s=qN+t$ with $0\le t<N$. On the good offsets from the physical interior decomposition, the center satisfies
$$c(qN+t)=a(t)\oplus I(q,t)\oplus\tau(q)M(t).$$
Here $\tau(q)$ is binary digit parity. Each of the $m$ neighbors has the same phase twist, since flipping any one bit changes $\tau$. The central twist may differ from that common neighbor twist. Therefore its $m$-direction flip degree is either $d_I(q,t)$ or $m-d_I(q,t)$, where $d_I$ counts high-direction flips of the strict-interior word. In both cases the absolute deviation about half is exactly $|m-2d_I|$. This local identity on arbitrary Boolean neighbor lists is kernel-verified in **ParityDegree.lean**, theorem **Rule30ParityDegree.degree_error**, at commit ac5079a0a9aaeef45b81fa19cf7b620cc4409cf4.

Let $d_C(s)$ count the flips in **all** $m+k$ binary directions. The $k$ remaining directions contribute between zero and $k$. If $B$ of the $N$ offsets are excluded from the decomposition, then at any prefix length $U\ge1$,
$$
\frac{\sum_{s<U}|m+k-2d_C(s)|}{(m+k)U}
\le \frac{k}{m+k}+
\frac{m}{m+k}\left[
\frac{\sum_{s<U}|m-2d_I(\lfloor s/N\rfloor,s\bmod N)|}{mU}
+\frac{B}{N}+\frac{B}{U}\right].
$$
At a good offset this follows by the triangle inequality and the exact identity above. At a bad offset the high-part error is at most $m$. There are at most $B(\lfloor U/N\rfloor+1)$ such indices. One can assign any Boolean values to the interior word on those offsets in this upper bound.

For even $m+k$, take target degree $D=(m+k)/2$. Any choice of $m,k$ making the right-hand side eventually at most $1/(2p)$ meets the verified registered degree condition at precision $p$. For odd $m+k$, rounding costs at most one additional unit in the numerator per site. All terms in the displayed bound except the absolute interior degree average are controlled by choosing the geometric cut and $m$ relative to $k$. A sufficiently small interior degree average at every precision is still the unproved analytic assertion.
