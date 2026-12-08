# Strongly regular leaves at prime orders

A nontrivial strongly regular graph on a prime number p of vertices is a conference graph. Its degree is (p−1)/2. This classical result is Lemma 10.3.4 in Chris Godsil and Gordon Royle, *Algebraic Graph Theory*, Springer, 2001, p. 222, DOI 10.1007/978-1-4613-0163-9.

For a fixed c and any sufficiently large even k in the Erdős 552(ii) square band, (k+c+3)² ≤ 2k(k−1)+1. At a prime order p in this band the zero-codegree leave of a k-regular quadrilateral-free graph has degree d=p−1−k(k−1). Its degree is positive, since p≥(k+c+1)², and satisfies 2d<p−1, since p<2k(k−1)+1. It cannot be strongly regular. This gives a second excluded class, including nontransitive strongly regular leaves. The unrestricted missing-order leaf still permits other nontransitive graphs.

## Independent modular argument for sparse strongly regular leaves

Let L be the adjacency matrix of a nontrivial strongly regular graph with parameters (p,d,λ,μ). Work over the field of p elements, write J for the all-ones matrix, and set U=L−dI and t=2d−λ+μ. Constant row sums give UJ=0. The common-neighbor counts give L²=(d−μ)I+(λ−μ)L+μJ. Hence U²+tU=μJ+bI for a scalar b. Applying both sides to the nonzero all-ones vector gives b=0, because p=0 in the field. The traces of U and J vanish, so tr(U²)=0.

Multiplication by U gives U³=−tU² and then U⁴=t²U². If t≠0, the matrix U²/t² is idempotent. It kills the all-ones vector and has zero trace. Its rank is less than p and equal to zero in the field, forcing rank zero. Hence U²=0, so tU=μJ. An off-diagonal nonedge forces μ=0 and an edge then forces t=0, a contradiction. Thus p divides 2d−λ+μ. As λ≤d, μ≤d and d>0, this implies p≤3d. This weaker bound alone excludes strongly regular leaves throughout the scheduled square band once k is sufficiently large relative to c.

The eight verified prime-band Lean modules and their receipts address vertex transitivity. The separate classical conference-graph implication above is a mathematical corollary. The written argument records precisely what an independent formalization of the sparse version must establish.
