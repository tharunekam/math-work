# Algebraic start graphs: a conditional modular expansion and obstruction

The [two-position grid proof](TwoPositionGrid.md) removes the restriction on curve degree and gives the stronger bound $|E_Q|\le r|A|$ for every $k\ge2$.

This note is a written elementary argument for the open modular progression child. It does not claim a stock checker verdict or solve the unrestricted child.

Let q>n be prime, let 1<=k<=q, let D be a set of distinct directions in [1,n], and let A be a set in F_q. Choose a start x_d for each d in D with

    x_d+t*d in A  (0<=t<k).

Write G={(d,x_d):d in D} for the start graph, viewed over F_q.

## Curve-incidence lemma

For a nonzero polynomial Q(X,Y) over F_q of total degree r with 0<=r<k, put

    E_Q={d in D: Q(d,x_d)=0}.

Then

    (k-r)|E_Q| <= r k |A|.                                    (1)

Proof: count pairs (d,t), d in E_Q and 0<=t<k, according to the ordered pair (t,y), y=x_d+t*d in A. For fixed (t,y), all eligible d are roots of the univariate polynomial Q(X,y-tX), whose degree is at most r. If this polynomial is not identically zero, there are at most r such d.

The identically zero case is equivalent to divisibility of Q by the linear factor Y+tX-y. This follows by division by a monic polynomial in Y, with remainder Q(X,y-tX). The factors for distinct (t,y) are irreducible and nonassociate: the coefficient of Y is 1, and t is distinct modulo q whenever the integer indices differ. Their product divides Q in F_q[X,Y], a unique factorization domain. Thus at most r pairs (t,y) are exceptional, in the entire t,y grid.

For any d, at most r of its k pairs can be exceptional (each t gives one y); the remaining k-r pairs each land in a nonexceptional cell. The nonexceptional cells have at most r preimages d each and there are at most k|A| cells. This proves (1). If r=0 then E_Q is empty, as required.

A useful special case is the graph of a single polynomial x_d=f(d), of degree at most r>=1: use Q=Y-f(X). In particular if r=1 and k>=2, at least one of the maps d->x_d+t*d is injective, giving the sharper |D|<=|A|.

## Covers by multiple curves

If G is covered by the zero sets of nonzero Q_1,...,Q_M, each of total degree r_i<k, assign every direction to one curve containing its point. Applying (1) separately and adding gives

    |D| <= |A| sum_i (r_i k/(k-r_i)).                         (2)

When all r_i<=k/2 and their sum is R, we get |D|<=2R|A|. Constants (degree zero) can be omitted. The bound does not require a relation between the starting points of different progressions beyond membership in the specified curves.

In the exact integer-power child R3.H2.R1.H2, fix j>=1. For any fixed alpha,beta>0 with alpha+beta<1/j, choose any prime q>n with q>=ceil(2 n^alpha), k=ceil(2 n^alpha), b=ceil(2 n^beta). Every direction family whose chosen start graph is covered by curves of degree at most n^alpha and total degree at most n^beta satisfies the desired expansion, and (n*k*b+1)^j<=n^(j+1) for all sufficiently large n. In particular graphs covered by curves of subpower total degree admit arbitrarily small power budgets. This is a structured-start result; the universal quantifier of the registered child is not discharged.

## Necessary condition on arbitrary deficient shifts

For the modular expansion itself, if |D|>b|A|, (1) implies

    |E_Q|/|D| < r k/[b(k-r)]  (0<r<k).

For degrees r<=k/2 the fraction is less than 2r/b. Hence a counterexample has a graph which cannot be covered by any collection of curves of degrees at most k/2 and total degree at most b/2. In particular no single curve of degree o(min(k,b)) can capture a positive fraction.

This applies directly to an unrestricted interval. Suppose the H=n*k*b slots m+1,...,m+H contain a Hall-deficient row family D. Partition the slots into b blocks of nk consecutive integers. Since the union of all row hits has size less than |D|, one block has fewer than |D|/b hits. Each row d<=n has a length-k progression of multiples in that block; choose the first k multiples, reduce them modulo q>max(n,k-1), and let A be the image of the union of all hits in the chosen block. The distinct directions remain distinct modulo q and |A|<|D|/b. Applying (1) gives the above algebraic complexity restriction to the actual row-start residues of that block, for every such q. This statement includes composite rows and uses no averaging over m. It complements the balanced-cycle restrictions already proved in the worker notes.

The main gap is to prove that the actual start graph of some sufficiently sparse block must contain many points on low-degree curves, or to obtain the required expansion without that structure. Arbitrary bivariate interpolation gives a vanishing polynomial of degree of order sqrt(|D|), by comparing the number of monomials with the number of linear constraints, which is generally much too large for the arbitrarily small power budgets. Thus interpolation alone does not close the argument.

Verification scope: the above is a written proof by polynomial division, unique factorization and finite counting. No Lean or catalog verification of this note is claimed.
