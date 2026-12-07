# Extending a rank-five short cap inside its section

Suppose the regular ternary model has 109 host planes in the projective space of a seven-dimensional vector space. Each plane contains four short axes forming a quadrangle. Every axis lies on at least one host, every nonshort axis lies on exactly one, and a short axis of weight \(w\) lies on \(1+3w\). The short axes form a cap. In this note, rank means vector-space dimension.

Let \(K\) have rank five and let \(S\) be the shorts in \(K\), of total weight \(W\). If \(a,b,c\) count the hosts intersecting \(K\) in a plane, line, point respectively, then all 109 hosts occur. Counting all axis incidences in \(K\) gives \(13a+4b+c=121+3W\), hence \(b=4+W-4a\) and \(c=105-W+3a\).

For **every cap extension** \(S\subseteq T\subseteq K\), count incidences of \(T\) with these same hosts. A new point has degree one because \(S\) already contains all shorts in \(K\). Each projective ternary plane contains at most four members of a cap, a line at most two, and a point at most one. It follows that
\[
 |T|+3W\ \le\ 4a+2b+c,\qquad |T|\le113-2W-a.
\]
One can take \(T\) maximal by inclusion since the space is finite. Bartoli, Marcugini and Pambianco classified caps in \(\mathrm{PG}(4,3)\) up to projective equivalence. Their Table 1 has a single complete cap of size at most 15. Its size is eleven. The other complete sizes are 16 through 20. [2012 classification, Table 1, page 3](https://arxiv.org/pdf/1203.0986)

An explicit representative of the complete eleven-cap is given by the columns in [the perfect-section note](RANK-FIVE-PERFECT-SECTION.md). Any four are independent, and each of the 110 complementary points lies on exactly one secant. Those two properties are preserved by projective equivalence. In particular, a section containing a whole host plane contains its quadrangle and cannot lie inside this eleven-cap. Therefore
\[
 2W+a\le97\quad\text{whenever }a>0
\]
and the same inequality holds whenever \(S\) is not projectively contained in the eleven-cap.

If \(W\ge49\), every complete extension has at most 15 points and is thus the eleven-cap. It follows that \(a=0\). To see that \(S\) already fills the eleven-cap, put \(n=|S|\) and let \(s\) count secant line intersections with hosts. At most \(4a+b+s+c\) short incidences are available. Thus \(s\ge n+3W-109-3a\), so at least \(6a+s\ge n+3W-109+3a\) distinct pairs of \(S\) are hosted. Two distinct hosts never contain the same pair since the line on two shorts contains nonshort axes of degree one. For \(n\le10\) and \(W\ge49\), the inequality \(\binom n2\ge n+38\) fails. Hence \(n=11\). In particular, at weights **49, 50 and 51** the whole section is the perfect eleven-cap, with no contained host.

At \(W=48\), a section with a contained host has exactly one such host, and every complete extension has size 16. Without a contained host the allowed complete sizes are 11, 16 and 17. At \(W=47\), at most three whole hosts occur. These restrictions concern sections of the conditional 2,187-point model. The cap classification is an external mathematical input, and a formal Lean verification of that classification is not recorded here.
