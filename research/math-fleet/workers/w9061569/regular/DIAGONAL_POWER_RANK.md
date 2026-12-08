# Diagonal-power rank obstruction for regular C4-free hosts

Independent verification scope, not an exact root solution. The established W18/G16/W103 adjacency-square identity and the preceding modular trace budget are inputs; the following test enforces the complete diagonal, not only its trace.

## Theorem

Let G be a simple D-regular C4-free graph on N >= 6 vertices, A its adjacency matrix, L its zero-codegree leave and B=A^2=(D-1)I+J-L. Work over any field K (including reduction modulo any prime). If B is cyclic, meaning its minimal polynomial has degree N, then the N by N matrix whose columns are diag(I), diag(B), ..., diag(B^(N-1)) has rank at most N-4.

Proof: put u=1 and H=ker(u^T). Since u^T B=D^2 u^T, (B-D^2 I) maps the full space into H. If a nonzero polynomial q of degree <=4 annihilates B restricted to H, then q(B)(B-D^2 I)=0, contradicting the degree-N minimal polynomial. This works also when the characteristic divides N and u belongs to H.

A and J commute with B. The centralizer of a cyclic matrix is its polynomial algebra: choose a cyclic vector v; for a commuting C, write Cv=q(B)v in the cyclic basis, then C B^i v=q(B) B^i v for every i. Thus A and J belong to K[B]. This is an N-dimensional vector space.

Because diag B=D u and B has zero-one off-diagonal entries and row sum D^2, diag B^2=(2D^2-D)u. Hence B-DI, B^2-(2D^2-D)I, J-I and A all belong to the kernel of the diagonal map on K[B]. The first three are independent: restricting a linear relation to H gives a polynomial of degree <=2, so all its coefficients vanish, including the coefficient of J-I. If A were in their span, its restriction to H would equal q(B|H) for some polynomial q of degree <=2. From A^2=B we get (q^2-X)(B|H)=0. The polynomial q^2-X is nonzero over every field (a nonconstant square has even degree, and a constant square cannot equal X). Its degree is <=4, a contradiction. Thus the kernel has dimension >=4, proving the theorem.

The same argument gives rank <=m-4 for any B of minimal polynomial degree m>=6 provided A and J both belong to K[B]. For arbitrary irregular hosts with cyclic B, any zero-diagonal square root lies in K[B]. In particular the linear system diag(sum a_i B^i)=0 and (sum a_i B^i)u=g must be consistent, where g is the original degree vector. This latter observation is not a claim that every irregular graph is excluded.

## Exact separation

Run diagonal_rank_audit.py (NumPy int64 arithmetic modulo primes at most 67, exact SymPy determinant and finite-field polynomial factorization; NetworkX actual graph controls). Deterministic degree-preserving switches of cyclic incidence matrices give square binary R with each row and column sum D and all distinct row intersections at most one. B=R R^T is positive definite with square integer determinant; L=(D-1)I+J-B is a simple regular leave candidate. The vector R^T x certifies all ordinary signed integer squared-norm and W103 rounded cut tests with the required sum D sum(x).

At (N,D)=(19,4),(29,4),(59,6),(67,6), the power ranks modulo N are N and diagonal ranks are N-3 (16,26,56,64), contradicting the theorem. Nevertheless the CRT construction gives explicit symmetric square roots over F_N with row sum D and trace zero. Their diagonals are nonzero. Thus the diagonal-rank test strictly strengthens the trace-only test at the indicated prime. It is independent of checking all sign choices in the square-root search. The exact determinants of R are -7096, -12100, -547982528688024, 56013308955116708904. At orders 29, 59 and 67 the reduction inequality N-D >= (D+1)^2 holds. The 67-vertex candidate also satisfies W103's exact even-regular square band (6+1+1)^2 <= 67 < (6+1+3)^2 at offset c=1. These are fixed finite degrees, not a construction at unbounded degree or universal exclusion at these orders.

The audit checked 109 graph/prime combinations, four with cyclic Gram matrix. The existing actual 23-vertex degree-four C4-free control attains rank N-4=19 modulo 5,7,11,23. This shows the uniform bound is sharp in these tests. Other modular or earlier obstructions on the separating candidates are not asserted to pass.

## Verification boundary

Mathematical proof; exact Python audit executed twice with byte-identical output. The accompanying Lean candidate concerns the scalar coefficient obstruction only, not the entire cyclic-centralizer or graph proof. No root filing. No shared owner or registry mutation.
