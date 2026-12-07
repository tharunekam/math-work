# Adding a single distance to an odd regular polygon

**Proposition.** Let \(P\) be the vertex set of a regular \((2k+1)\)-gon in the real Euclidean plane with \(k\ge4\). If adjoining a point \(x\notin P\) adds at most one positive distance to the distance set of \(P\), then \(x\) is its circumcenter. Conversely, the center adds exactly one distance.

In particular a planar set containing a regular nonagon and two further distinct points determines at least six distances. The polygon and its center attain the one-point bound for every odd order in the proposition.

## Projection onto a symmetry axis

Normalize the circumradius to one and write \(\theta=\pi/(2k+1)\). The squared chord lengths, including zero, are
\[
s_j=2-2\cos(2j\theta),\qquad 0\le j\le k.
\]
They are strictly increasing. The \(2k+1\) distances from \(x\) to the vertices have at most \(k+1\) values. Some two agree. Their perpendicular bisector is a reflection axis of the polygon; because its order is odd, this line passes through a vertex. Explicitly, the perpendicular bisector of vertices numbered \(a,b\) has line angle \((a+b)\theta\) modulo \(\pi\); the congruence \(2v\equiv a+b\pmod{2k+1}\) identifies a vertex on the line. Move that vertex to \((1,0)\) and write \(x=(t,0)\) for signed \(t\). When \(t\ne0\), the distinct squared distances from \(x\) are exactly
\[
q_j=1+t^2-2t\cos(2j\theta)=(t-1)^2+t s_j,\qquad 0\le j\le k.
\]
There are \(k+1\) of them. Thus all \(k\) original positive squared lengths \(s_1,\ldots,s_k\) must occur, and deleting one \(q_l\) leaves exactly that set.

## Interior deletions

Put \(g_j=s_j-s_{j-1}=4\sin\theta\sin((2j-1)\theta)>0\) for \(1\le j\le k\), and \(h=2\cos(2\theta)\). The sine addition formula gives
\[
h g_j=g_{j-1}+g_{j+1}\quad (2\le j\le k-1).
\]
The gaps \(g_2,\ldots,g_k\) between the target \(k\) lengths obey this recurrence at every interior position. Reversing a sequence or multiplying all terms by a common nonzero scalar preserves the recurrence. Hence the sorted gaps after deleting \(s_l\) from \(s_0,\ldots,s_k\) must obey it too.

For \(1<l<k-1\), the merged gap \(g_l+g_{l+1}\) is interior. The recurrence there would require
\[
h(g_l+g_{l+1})=g_{l-1}+g_{l+2}.
\]
Adding the original two recurrences shows the left side exceeds the right side by \(g_l+g_{l+1}>0\). If \(l=1\), the recurrence at its right neighbor \(g_3\) acquires the extra term \(g_1>0\). If \(l=k-1\), the recurrence at the left neighbor \(g_{k-2}\) acquires \(g_k>0\). Both neighbors are interior in the shortened gap sequence, including for \(k=4\).

## Endpoint deletions

If \(l=0\), the map sends \(\{s_1,\ldots,s_k\}\) onto itself. Its slope has absolute value one. An increasing map therefore has \(t=1\), which is the chosen polygon vertex. Reversal would force equal first and last gaps, \(g_2=g_k\), whereas \(\sin(3\theta)>\sin(2\theta)\).

If \(l=k\), the source gaps are \(g_1,\ldots,g_{k-1}\). An increasing map forces \(g_2^2=g_1 g_3\). The difference is strictly positive:
\[
g_2^2-g_1g_3=(4\sin\theta)^2\sin^2(2\theta)>0.
\]
A decreasing map forces \(g_2 g_1=g_k g_{k-1}\) by comparing the two end gaps. After cancellation this reads
\[
\sin(3\theta)\sin\theta=\sin(2\theta)\sin(4\theta).
\]
Indeed \(\sin(2\theta)>\sin\theta\) and \(\sin(4\theta)>\sin(3\theta)\), since \(0<4\theta\le4\pi/9<\pi/2\).

Thus an external \(x\) must have \(t=0\). The unit circumradius is new, because a chord of length one would subtend a central angle \(\pi/3\); that would require \(2k+1\) divisible by six. This proves the proposition.

The argument is a mathematical proof. The general analytic proposition and its full geometric transport have not yet been accepted by the Lean checker. The separate finite model enumerations refer to the four-distance pattern bank.
