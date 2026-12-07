# Further restrictions on an interior counterexample

Use the notation and support-minimal compact representative from REDUCTION.md, with objective P=3Σᵥpᵥrᵥ²+KM for any K≥6. The boundary charge and Euler argument extend as recorded in TWO_ACTIVE.md. In particular all weights lie in (0,1), every first derivative of P vanishes, both part masses exceed 1, and Z=D₁ lies in (0,1/2). Let S be the strictly active vertices with Uᵥ<1. Let h_A and h_B denote their total weights in the two parts. A vertex with Uᵥ=1 has zero residual and belongs to the wall set.

## Positive side scalings give a strict-active mass constraint

Multiply the weights on A by λ and those on B by μ. Split the missing mass into M_A from faces with two vertices in A and M_B from faces with two vertices in B. For λ,μ sufficiently close to 1 with λ,μ≥1, every wall row has zero residual throughout the perturbation. Each strictly active row stays strictly active. The varying objective is therefore a polynomial on this one-sided neighbourhood.

Let Z_A=Σ_{v∈A}pᵥrᵥ, Z_B=Σ_{v∈B}pᵥrᵥ and X_A=Σ_{v∈A}pᵥrᵥ², X_B=Σ_{v∈B}pᵥrᵥ². The two first derivatives at (1,1) vanish. Direct expansion gives

    3X_A+6X_B−6Z_B+K(2M_A+M_B)=0,
    6X_A+3X_B−6Z_A+K(M_A+2M_B)=0.

Consequently

    K M_A=4Z_B−2Z_A−3X_B,
    K M_B=4Z_A−2Z_B−3X_A.

The Hessian of the polynomial at (1,1) is

\[
\begin{bmatrix}
6h_B-4Z & -2Z\\
-2Z & 6h_A-4Z
\end{bmatrix}.
\]

Every nonnegative side-scaling direction is feasible. The displayed quadratic form is therefore copositive. Its off-diagonal entry is negative. A symmetric two-by-two matrix with nonnegative diagonal entries and a negative off-diagonal entry is copositive precisely when it is positive semidefinite. To see the required determinant inequality, substitute the nonnegative vector (√H₂₂,√H₁₁), treating a zero diagonal entry separately. It follows that

    h_A≥2Z/3,     h_B≥2Z/3,
    (6h_A−4Z)(6h_B−4Z)≥4Z²,
    h_A+h_B≥2Z.

These bounds use U<1 even when wall vertices are present. If there are no wall vertices, the final bound is strict. At equality the radial second derivative would vanish while the cubic coefficient of P(sp) is 3Σ_{v∈S}pᵥUᵥ²+KM>0. A sufficiently small negative radial perturbation would then lower P, contradicting local minimality.

## The full maximal second-order matrix

Let S̄={v:Uᵥ≤1}. For arbitrary real perturbations of the weights, including directions through walls, define a symmetric matrix Q by

    Qᵢⱼ = Σ_{u∈S̄,u→i,u→j}pᵤ
           −rᵢ·1_{i→j}−rⱼ·1_{j→i}+(K/6)Mᵢⱼ,

where Mᵢⱼ is the sum of the remaining vertex weights in missing faces containing distinct i,j, and Mᵢᵢ=0. The coefficient of ε² in P(p+εd) is at most 3dᵀQd. A wall row contributes pᵤ(−δUᵤ)₊² to its variance, bounded by pᵤ(δUᵤ)². The other terms have their ordinary polynomial expansions. Since the first derivative vanishes and p is a local minimum, Q is positive semidefinite.

If sᵢ=Σ_{u∈S̄,u→i}pᵤ, direct multiplication using the stationary equations yields

    Qp=s−r.

For two vertices i,j in the same part, the direction eᵢ−eⱼ gives

    K Mᵢⱼ≤3Σ_{u∈S̄, u distinguishes i and j}pᵤ.           (1)

Here u distinguishes i and j when their orientations toward u differ. The same-part first-order variance terms are linear and have zero second derivative in this direction. The missing face {i,j,u} contributes −Kpᵤε². For K=6 this bounds the missing marginal by half the active distinguishing mass. For K=8 the factor improves to 3/8.

## Exact cover constraints for an endpoint pair

Fix i,j in A and partition their distinguishing vertices into

    X={u:i→u→j},       Y={u:j→u→i}.

Let T={u:{i,j,u} belongs to C}. Every essential missing face is a directed two-edge path, since it belongs to a private alternating square. Thus T is a subset of X∪Y. For x∈X\T and y∈Y\T, the square i→x→j→y→i has its two faces containing both i,j present. At least one of {i,x,y} and {j,x,y} must belong to C. If x₀ and y₀ are the total weights of X\T and Y\T, this gives the exact lower bound

    Σ_{x∈X\T,y∈Y\T}pₓpᵧ
      [pᵢ·1_{{i,x,y}∈C}+pⱼ·1_{{j,x,y}∈C}]
      ≥min(pᵢ,pⱼ)x₀y₀.                                   (2)

Together, (1) and (2) constrain missing faces from both sides. They apply symmetrically when i,j belong to B.

## A stationary deletion criterion at any positive vertex weight

The deletion argument in REDUCTION.md also applies whenever Uᵥ≥1, Mᵥ=0 and every incoming vertex of v has zero residual. Its proof uses the outneighbour mass s=Uᵥ≥1 and the absence of missing faces through v. These conditions hold independently of the value of pᵥ.

At a stationary point with Uᵥ≥1 and Mᵥ=0, the marginal equation gives

    Σ_{u→v}pᵤrᵤ=(K/6)Mᵥ+rᵥ²/2=0.

All weights are positive, so every incoming residual is zero. Deleting v and its incoming neighbours then weakly decreases P while retaining mass at least Uᵥ≥1. Support minimality excludes this possibility. Hence every vertex with Uᵥ≥1 has Mᵥ>0.

For a strictly active vertex, the same marginal equation already gives positive incoming residual mass because rᵥ>0. It follows that every vertex has an incoming strictly active vertex. The strictly active vertices in A have outgoing neighbourhoods covering all of B. Each such vertex has outgoing mass less than 1, so

    |S∩A|>mass(B),       |S∩B|>mass(A).

In particular each part contains at least two strictly active vertices. Every strictly active vertex has an incoming strictly active vertex, so the induced directed graph on S contains a directed cycle. A shortest directed cycle in a bipartite tournament has length four. Its cover supplies a missing face all of whose vertices are strictly active.

## Relation to the existing complete multipartite result

Razborov establishes the sharp asymptotic 4/9 lower density for the Fon-der-Flaass interpretation of induced-directed-square-free complete multipartite orientations. Section 4.2 obtains low-outdegree vertices from the acyclic two-part restriction. The present square-cover objective includes a missing-face charge for directed squares, and the unrestricted square-cover inequality remains open in this work. [Razborov, arXiv1008.4707](https://arxiv.org/abs/1008.4707)

The accompanying script checks the general Hessian identities, endpoint-pair identities and cover charges with exact fractions at coefficients 6 and 8. It also independently checks the generalized deletion at positive weights below 1. These diagnostics accompany the mathematical arguments above.
