# Edge rules with independent labels on the cube vertices

Consider a fixed square-free \(H\subseteq Q_n\), randomly relabelled by a uniform cube isometry. Denote its edge density by \(p\) and its empty-square fraction by \(v\). On the even vertices sample independent labels from any probability space, and on the odd vertices independently sample labels from a second space. All labels are independent of the chosen isometry. In direction \(i\), each edge may apply any Boolean rule to its input edge bit and its two endpoint labels. It may also use a private random seed, independent across physical edges and of all previous choices. Each direction may use a different rule. Write \(p',v',\rho'\) for the expected output edge, empty-square and full-square fractions, respectively. Expectations here also include uniform sampling of the marked edge or square.

Let \(a_i(u,w)\in[0,1]\) be the private-seed probability to output one at the even/odd label pair \((u,w)\) when the input bit is zero. Write \(a=E_i\int a_i\). Then
\[
 \boxed{\quad \rho'\ \ge\ v
    \left(\frac{n a^2-a}{n-1}\right)_+^4.\quad}                  \tag{1}
\]
In particular, if \(v>0\), then \(a\le 1/n+(\rho'/v)^{1/8}\). The mean Hamming distance \(d\) from the actual relabelled input to the output is exactly
\[
                    d=2(1-p)a+p-p'.                              \tag{2}
\]
Thus along any sequence with \(v\) bounded below, asymptotically preserving density and allowing only a vanishing fraction of full squares forces the output to agree on \(1-o(1)\) of all physical edges with its particular input copy. No bound on label entropy, rule complexity, or dimension of a common sketch is used. The labels need not vary slowly between adjacent vertices.

For the proof, fix directions \(i\ne j\). On an input-empty physical square with independent even labels \(u,u'\) and odd labels \(w,w'\), every output side is accepted with conditional probability at least the value at its label pair of \(K=a_i a_j\). The private seeds at the four sides are independent. The expected product of these four lower bounds is
\[
 E_{u,u',w,w'} K(u,w)K(u,w')K(u',w)K(u',w')\ \ge\ (\textstyle\int K)^4.
\]
This is the elementary four-cycle inequality: take the square of the common-neighbor integral conditional on \(u,u'\), apply Jensen, and apply Jensen again to the resulting two independent even labels conditional on \(w\). The isometry makes the input square empty with probability \(v\) at every prescribed location and ordered direction pair. Finally
\[
 E_{i\ne j}\int a_i a_j
 =\frac{n\int (E_i a_i)^2-E_i\int a_i^2}{n-1}
 \ge\frac{na^2-a}{n-1}.
\]
Jensen across directions proves (1). The rate follows either by solving the quadratic or observing that \(a\ge1/n\) gives \((na^2-a)/(n-1)\ge(a-1/n)^2\). Additions have mean \((1-p)a\); subtract their signed gain in density to obtain (2).

### When the input vacancy vanishes

The conclusion about vacancies also holds across sequences on which \(v\to0\). Sample the private seed in advance to regard each edge rule at fixed labels as a truth table on one input bit. Let \(\alpha,\beta\) be the mean probabilities of the constant-zero and constant-one tables on a random direction and pair of labels. Repeating the four-cycle argument for the constant-one tables gives
\[
 \beta\le 1/n+(\rho')^{1/8}.
\]
Indeed four such tables guarantee a full output square for every input. The remaining nonconstant tables either copy or complement. Independence from the uniform input isometry therefore gives
\[
 p'\le\tfrac12+|p-\tfrac12|-(\alpha-\beta)/2.
\]
Condition on all tables on a fixed square. A constant-one side prevents emptiness. Constant-zero sides occur with probability at most \(4\alpha\). If all tables are nonconstant, the two input patterns giving an empty or a full output are complements. Let \(f_j\) be the input fraction of squares of size \(j\). Cube isometries are transitive on each class of one-edge and three-edge orientations, and preserve each of the two classes of two-edge patterns even after complementation. Thus the difference between the probabilities of a given pattern and its complement has magnitude at most
\[
  D=\max\{v,\ |f_3-f_1|/4\}
    =\max\{v,\ |p-\tfrac12+v/2|\},
\]
using \(f_3-f_1=4p-2+2v\). It follows that \(v'\le \rho'+4\alpha+D\).

For completeness \(v\to0\) on square-free inputs implies \(p\to1/2\). Write \(\sigma_i(x)=1\) or \(-1\) according as the marked edge is retained or missing. The average of \(\sigma_i\sigma_j\) over four corners is one on an empty face, minus one on a face with two opposite retained edges, and zero on every other allowed face. Cauchy applied to the signed degree then gives \((2p-1)^2\le1/n+(n-1)v/n\).

Combining the two cases, if \(p'\ge p-o(1)\) and \(\rho'=o(1)\), then \(v'=v+o(1)\) on **every** sequence of square-free inputs. To justify the quantifiers take any convergent subsequence of input vacancy, using (1)-(2) when its limit is positive and the preceding bound when it is zero. Arbitrary graph-dependent postprocessing changing expected fraction \(\eta=o(1)\) of physical edges also fits: producing a square-free final graph implies \(\rho'\le4\eta\), and changes the edge and vacancy densities by at most \(\eta,4\eta\). For positive limiting vacancy (2) gives agreement with the original input as well; vanishing initial vacancy only asserts the vacancy conclusion. The proof concerns a single isometric input and independent vertex labels.
The additive term \(1/n\) in the estimate for \(a\) is necessary, even when every input square is empty. For odd \(n\), label both shores independently and uniformly in the cyclic group of order \(n\), and identify the directions with this group. Retain a direction-\(i\) edge exactly when its endpoint labels sum to \(i\). Each such edge has retention probability \(1/n\). On a square whose opposite retained edges have labels \(i,i\) and \(j,j\), summing the four vertex labels in the two ways gives \(2i=2j\), which forces \(i=j\). Distinct directions therefore never produce a full square, for any realization of the labels. The finite replay includes every label rectangle in odd dimensions from three through fifteen.
