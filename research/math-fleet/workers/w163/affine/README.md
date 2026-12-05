# Restricting a translation-invariant template to binary affine space

Let V be a finite-dimensional vector space over F₂. Three distinct vertices lie in a unique affine plane, and its four triples are translates of each other. Thus a translation-invariant triple template amounts to a sign s(L) on each two-dimensional direction L. The four-face parity of every affine plane is zero.

Now fix a three-dimensional direction W. Its seven planes are the kernels of the seven nonzero linear functionals u on W. Define the linear functional
S_W = ∑_{u≠0} s(ker u)u.
For four affinely independent vertices spanning a translate of W, let v be their vector sum. This belongs to W and is independent of the choice of affine origin. The normals to the four face planes are precisely the four functionals u with u(v)=1. Indeed, one such normal takes one common value on its face and the opposite value at the remaining point. Its value on the vector sum is therefore one. The four normals are different, and exactly four of the eight functionals evaluate to one on nonzero v. The parity of the tetrahedron is consequently S_W(v).

This gives a concrete target. Choose the line signs on F₂^m so that every k-set contains four affinely independent vertices with S_W(v)=1. An unbounded sequence of m/k² would separate the mixed triple endpoint. An all-zero syndrome on W makes every coset of W completely compatible. More generally, a candidate must avoid large vertex sets annihilated by all the relevant local syndromes. The 3-space identities are elementary incidence facts. The unrestricted construction remains open.

The reference script checks the formula for each of the 128 signings of the seven directions in F₂³ and all 70 unordered quadruples, including the affine planes. Run python field_parity.py.

## Exact rank on an affine subspace

On a d-dimensional subspace with n=2^d points there are L=(n−1)(n−2)/6 direction planes. A line signing has zero tetrahedron parity throughout the subspace precisely when there is a function f on the nonzero vectors with s(span(a,b))=f(a)+f(b)+f(a+b) for all independent a,b. Hence the compatible signings form a subspace of dimension n−1−d, and the obstruction has rank L−(n−1−d).

Here is an elementary proof. Extend f by f(0)=0. For the reverse direction, put c(a,b)=s(span(a,b)) on independent pairs and c=0 on dependent pairs. On the ordered vertices 0,a,a+b,a+b+c′, zero tetrahedron parity says that
c(a,b)+c(a+b,c′)=c(b,c′)+c(a,b+c′).
This identity persists when the four vertices repeat: zero faces on repeated vertices vanish and the two equal remaining faces cancel. The operation (a,e)+(b,h)=(a+b,e+h+c(a,b)) on W×F₂ is thus associative, commutative by symmetry, and every element is its own inverse. It defines a vector space over F₂. Lifting a basis of W gives a linear section of the projection onto W, of the form a↦(a,f(a)). Its additivity gives the asserted expression for c. Conversely, colour each edge {x,y} by f(x+y); its coboundary has the prescribed triple signing, and every tetrahedron has even parity.

Two functions give the same line signing exactly when their difference extends to an additive map on W. The kernel therefore has dimension d. Uniform independent line signs make any given affine d-space compatible with probability exactly 2^(−L+n−1−d), which includes all affine planes with probability one. The rank program directly row-reduces both incidence matrices in dimensions one through six. A calculation of the expected number of compatible affine subspaces alone does not determine existence in a specific template.

## Adding one binary coordinate

Write the new space as W×F₂. A direction plane is either inside W or has exactly two vectors outside W. The latter vectors are uniquely (x,1),(y,1) with x≠y, giving a one-to-one correspondence between crossing directions and unordered edges {x,y} of W. Extending a line template on W is therefore exactly the choice of one arbitrary graph labelling g on W. Both layers inherit the original template.

For a tetrahedron with three vertices a,b,c in one layer and vertex d in the other, its parity is the old sign of the triple a,b,c plus the triangle sum of g on a+d,b+d,c+d. With vertices a,b in one layer and c,d in the other, its parity is the graph sum around the parallelogram with vertices a+c, b+c, b+d, a+d, in that order. In the degenerate case a+b=c+d, opposite edges cancel in pairs. These identities follow by listing the two crossing vectors of each triple's direction. They give exact constraints for a dimension-raising construction: a surviving split set has compatible parts, passes every cross triangle, and passes every cross parallelogram. A growing construction needs a graph sequence that prevents large surviving split sets without allowing them inside either layer.

The lift program compares these identities with direct four-face enumeration on every one of the 128 binary three-space templates and on 24 seeded binary four-space templates.

## A criterion on the product of the two parts

Fix nonempty projections A,B in W of the two layers of a candidate set. Suppose A and B are internally compatible. Choose pair primitives α on A and β on B whose triangle sums equal the corresponding template signs; choosing a base vertex in each part constructs them. Make a grid with vertices (a,b) in A×B and join pairs in the same row or column. Give horizontal edge (a,b)–(a′,b) the label g(a+b,a′+b)+α(a,a′). Give vertical edge (a,b)–(a,b′) the label g(a+b,a+b′)+β(b,b′).

The split set is compatible exactly when these grid labels are differences of a single Boolean vertex potential. The triangle tests in individual rows and columns are precisely the 3+1 parity tests from the lift. The elementary rectangles are the 2+2 tests, since each α and β edge occurs twice. These triangles and rectangles span the cycle space: fix a base row and column, define the potential along them and then along each parallel row; within-row triangles and the rectangles with the base row force all remaining edge equations. This equivalence remains valid if two distinct grid positions represent the same sum in W. In that case the grid positions remain distinct but the corresponding g variables can repeat.

If the sum map A×B→W is injective, every grid edge corresponds to its own independent bit under an unbiased random g. Writing a=|A| and b=|B|, there are E=b·binom(a,2)+a·binom(b,2) grid edges and ab vertices. Exactly 2^(ab−1) edge labellings arise from potentials, since the grid is connected and complementary potentials have the same differences. The compatibility probability is exactly 2^(−E+ab−1). Thus an average-case improvement in the mixed test, given the compatible parts, must use repeated sum positions, non-uniform graph selection, or stronger information on which parts can survive. Testing only injective-sum pairs cannot capture such a gain.

The grid check compares its potential with direct tetrahedron parity for every nonempty ordered pair of parts in the four-point halfspace and all 128 extensions, and verifies the exact probability on each injective-sum split.
