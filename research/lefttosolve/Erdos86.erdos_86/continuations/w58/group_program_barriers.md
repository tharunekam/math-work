# Sparse quotient instructions and a modulus-three obstruction

The cube theorem for nilpotent group programs is proved in *group_program_rows.md*, using the abelian polynomial and symmetry-block theorem of *finite_group_rows.md*. The present note gives a sparse extension to ambient nonnilpotent groups and a limitation of binary pointwise polynomial subrows. Independent finite-group replays are included below.

The standard group-program model and nonnilpotent universality result are described by Tesson and Thérien and by Chen in Theorem 13. The bounded-degree prime-field encoding for finite nilpotent groups is classical. [Tesson and Thérien](https://eccc.weizmann.ac.il/report/2001/005/) · [Chen](https://eccc.weizmann.ac.il/report/2001/067/download/) · [Barrington](https://web.cs.umass.edu/publication/docs/1990/UM-CS-1990-059.pdf)

## Sparse excursions from a normal nilpotent subgroup

A stronger conclusion applies to programs over a fixed finite group \(G\) with a fixed normal nilpotent subgroup \(N\). For row \(i\), mark a variable \(j\) whenever some instruction conditional on \(j\) has two different images in \(G/N\). All instructions have one input bit. The order, length, repeated inputs and acceptance sets are otherwise unrestricted.

Put \(h\) for the number of rows of mean greater than \(1/2+\epsilon\). Among their indices form the graph in which a pair is an edge if either row marks the other variable. Its independence number is bounded by \(R(G,N,\epsilon)\), independently of dimension. In particular a persistent positive edge surplus forces a positive density of marked pairs among its high rows. If the total number of marked row-variable incidences is \(o(n^2)\), then the graph density has upper limit at most \(1/2\).

To prove the independent-set bound, take any independent set \(S\) of high rows and freeze all its outside bits on one assignment attaining at least their original average density. Every unfrozen instruction now has the same coset in both outcomes. Choose its baseline element \(a_j\) and write its two values as \(u_j(x)a_j\), \(u_j(x)\in N\). Moving all baselines to the right conjugates each \(u_j(x)\) by a fixed prefix product of the baselines; normality keeps it in \(N\). The final constant product is absorbed into the acceptance set. Thus every remaining row on this whole face is an \(N\)-program. The fraction of its rows exceeding \(1/2+\epsilon/2\) is bounded below by a positive constant depending only on \(\epsilon\). The nilpotent theorem in *group_program_rows.md* for \(N\) bounds \(|S|\). Turán's theorem then gives at least \(h(h-R)/(2R)\) marked unordered pairs when \(h>R\). This also covers an arbitrary number of uses of each marked variable.

## A limitation of binary low-degree subrows

Using each bit once, the cyclic group of order three computes \(f(x)=1_{\{|x|\not\equiv0\pmod3\}}\), whose mean tends to \(2/3\). For every \(d\ge1\), the largest number of bits on which a nonzero binary polynomial of degree at most \(d\) can satisfy \(P\le f\) is exactly \(3d\). This is the binary, modulus-three case of the general immunity theorem of Beck and Li. [Beck and Li, 2013](https://arxiv.org/abs/1304.0713)

For residues \(a=0,1,2\), set \(B(0,a)=a\) and
\[
 B(d,a)=\max\{3d+a,\ 2+B(d-1,a-1\bmod3)\}.
\]
On \(m\ge B(d,a)\) bits, any polynomial of degree at most \(d\) over \(\mathbb F_2\) vanishing on the weight class \(a\bmod3\) is zero. For \(d=0\) the class is nonempty. For \(d>0\), for each transposition of coordinates take the difference \(P(1,0,y)+P(0,1,y)\). The multilinear expansion shows it has degree at most \(d-1\), and it vanishes on the class \(a-1\bmod3\). Induction makes that difference identically zero. All transpositions therefore preserve \(P\), whose unique multilinear expansion is a linear combination of the elementary symmetric polynomials through degree \(d\). Their values at weight \(w\) are \(\binom wj\) modulo two. At the weights \(a+3k\) for \(0\le k\le d\), the evaluation determinant over the integers is \(3^{d(d+1)/2}\): use the Vandermonde determinant and the leading coefficients \(1/j!\) of the binomial polynomials. It is odd, proving injectivity over \(\mathbb F_2\). The recurrence gives \(B(d,0)=B(d,1)=3d+1\), \(B(d,2)=3d+2\) for all \(d\ge1\).

On \(3d\) bits, take \(P=(x_1+x_2)Q(x_3,\dots,x_{3d})\). In \(3d-2\) variables, the \(d\)-dimensional space spanned by the elementary symmetric polynomials of orders zero through \(d-1\) has a nonzero member \(Q\) vanishing at all \(d-1\) weight levels congruent to two modulo three. This \(P\) is nonzero and vanishes at every weight divisible by three. Thus even a single residue program of width three precludes uniformly bounded-degree binary subrows of positive mass on growing cubes. The simultaneous polynomial argument uses the different field characteristics essentially.

The proofs in this note are mathematical. Run `node finite_group_programs.js` and compare stdout with `finite_group_programs.json`. The replay computes the dimensions 8, 7, 5, 3, 1, 0 for consecutive powers (starting at zero) of the augmentation ideal of the order-eight dihedral group, tests 4,225 programs, computes binary restriction ranks for the modulus-three obstruction, and checks the commutator construction for all 256 three-bit and 65,536 four-bit truth tables.
