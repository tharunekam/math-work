# A conditional cycle reduction at maximum rooted tail weight five

Session: sess-20261210-0059-a615. This is a mathematical checkpoint, not
a completed exclusion of maximum five or a checked proof of mask 4681.

## Exact premises

Let B be a valid 35 by 35 incidence matrix (cubic, bipartite girth at least
ten). Use D and D' for the four distant labels on the two sides: a pair
is distant precisely when it has no path of length at most four in the
incidence graph. Use E = D B = B D'. For an incidence x-l let

    e(x,l) = (D E)[x,l] = (E D')[x,l].

Assume that every incidence has e at most five. Additionally assume that
every root of weight five has adjacent degree-two labels in its 4 by 4
tail. The latter premise follows from the catalogue and an exclusion of
4396: the only weight-five masks are 4396 and 4681, their degree-two
row and column miss each other in the former and meet in the latter.
This note must not be used to assert that 4396 has been excluded.

## Constructing the active involution

For each x the row sum of E is 12. For an incidence x-l every entry
E[x,z] with z in D'(l) is at least one: l itself contributes to (B D')[x,z].
Thus e is at least four. By the exact root moment identity,

    sum_{l adjacent to x} (e(x,l)-4) = sum_z E[x,z] (E[x,z]-1).

The left side is at most three, the right side even and nonnegative.
The same argument holds with the colors switched. Consequently E has only
entries 0, 1, 2; at most one 2 occurs in each row and in each column.

Let H be the subgraph of weight-five incidences and T[x,z] the indicator
of E[x,z]=2. Each vertex in H has degree zero or two. The nonisolated
vertices are precisely the rows and columns with a 2. T is therefore a
bijection f from active points to active lines. Write g for its inverse.
At an incidence x-l, every term E[u,l] for u in D(x) is at least one, too.
Adding the surplus in both expressions gives

    e(x,l) = 4 + (D T)[x,l] = 4 + (T D')[x,l].

In particular for each edge x-l of H, y=g(l) lies in D(x), and z=f(x)
lies in D'(l). The row of y in the rooted tail has sum E[y,l]=2, and
the column of z has sum E[x,z]=2. By the second premise y-z is an
incidence. It is also in H: x lies in D(y) and T[x,z]=1, so its weight
is five by the same surplus identity. Hence the map x ↦ f(x), l ↦ g(l)
is a color-switching involutive automorphism of the active graph. It fixes
no edge, since x and f(x) are not incident (the two distant lines through
x counted by E[x,f(x)] cannot exist if f(x) itself passes through x).

## The point-side 2-factor

On active points define Y[x,y] = H[x,f(y)], equivalently Y = H Tᵀ.
The involution proves Y symmetric. It is loop-free and 2-regular, and
Y is a subgraph of D. For an active point x, the two Y-neighbors of x
are both incident with f(x). These are the unique linked pair in D(x):
each linked pair in D(x) would contribute a 2 to E[x,*], and the row
has exactly one such entry. The linked adjacency through H is exactly

    H Hᵀ - 2I = Y² - 2I

on active points; the off-diagonal counts are 0 or 1 by girth.

Index a component of Y by points x_i modulo k, set l_i=f(x_i). Its
incidences in H are exactly x_i-l_{i-1} and x_i-l_{i+1}. If k is even,
these are two cycles each of length k in H, so k is at least ten. If k
is odd, this is one cycle of length 2k, hence k is at least five. For
k=5, the path x_0-l_4-x_3-l_2-x_1 has length four, contradicting
x_1 in D(x_0). Thus an odd k is at least seven. This already excludes
exactly five active points. The previously derived divisibility of the
active count by five would leave 10, 15, 20, 25, 30 and 35, plus zero.

## Forced constraints on the third incidences

Let t_i be the third line through x_i and s_i the third point on l_i,
where “third” means the unique incidence outside H. The lines t_i and
t_{i+1} are distant, and dually s_i and s_{i+1} are distant. Indeed,
N(x_{i+1}) = {l_i,l_{i+2},t_{i+1}}. Of these, l_i and l_{i+2}
are both distant from l_{i+1}, since Y on lines is transported by f.
Only l_i is distant from l_{i-1}: the row sum of x_{i+1} in the
root (x_i,l_{i-1}) equals one as its unique degree-two row is x_{i-1}.
Thus neither active line through x_i is distant from t_{i+1}. But E[x_i,
t_{i+1}] is positive because x_{i+1} is distant from x_i. Using E=B D'
forces t_i to be distant from t_{i+1}.

Also x_i and l_i have distance exactly five. If there were a path
of length one or three, every line through x_i would be within four
of l_i. This contradicts the two distant lines through x_i. The remaining line t_i is not distant from l_i, and
therefore supplies a length-five path. Every such path begins with t_i
and ends via s_i because the other neighbors are distant. Its middle
length-three segment is unique by girth. These constraints require no
assumption about whether the vertices t_i or s_i are active elsewhere.

In fact t_{i-1} and t_{i+1} are distinct, since otherwise x_{i-1}
and x_{i+1} would share both l_i and a second line. They also have no
common point, since such a point would close a cycle of length at most
six through x_{i-1}, l_i, x_{i+1}. Dually s_{i-1}, s_{i+1} have
no common line. Thus if three consecutive third lines are active, they
cannot trace two consecutive edges of the transported Y relation: the
outer labels of such a triple would necessarily have a common point.
