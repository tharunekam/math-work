# Exact derivative-one count for every negative Gold exponent

Let F=GF(2^n), let d>0 satisfy d ≡ −(2^k+1) mod (2^n−1), and let t=gcd(n,k), q=2^t, l=n/t. Write c=2 when t is even and c=0 when t is odd. The number of solutions of (x+1)^d+x^d=1 in F equals

* 2q+4−c if 3 divides l;
* 2+c if 3 does not divide l.

This is an exact count in one derivative fiber, not a classification of its maximum in the second case. When 3|l it excludes the entire reciprocal and Frobenius class from uniformity four and strengthens the earlier norm-subgroup bound. No coprimality assumption on d is needed. The convention d>0 is necessary at 0.

**Factorization.** The endpoints 0 and 1 always solve the equation. For other x put y=x^(2^k); then y,y+1 are nonzero and the equation is 1/(xy)+1/((x+1)(y+1))=1. Clearing denominators gives exactly (xy+y+1)(xy+x+1)=0 in characteristic two. Thus the k-th Frobenius σ sends x either to T(x)=1/(x+1) or to T^{-1}(x)=1+1/x. These two rational maps have order three on the projective line; their common fixed points are the two roots of X²+X+1. Endpoints 0,1,∞ form a 3-cycle for T and are fixed by σ, so none is counted in either projective equation.

**If 3 does not divide l.** Iterating σ^l=id forces T^l(x)=x. Hence T(x)=x, and the equation also asks σ(x)=x. These are the primitive cube roots of unity in GF(q), exactly c elements.

**If 3 divides l.** Three iterations give σ³(x)=x. Its fixed field is L=GF(q³), since gcd(n,3k)=3t; on L the k-th Frobenius is either x↦x^q or its inverse. These choices exchange the two alternatives, so count one for the q-th Frobenius. Let V be the kernel of Tr_{L/GF(q)}; it has q² elements, since the trace is linear and Tr(1)=1. For u≠0 in V, x=u^q/u satisfies x^q=(u+u^q)/u^q=1+1/x. Multiplying u by GF(q)^× leaves x unchanged and these are exactly the fibers. Conversely every solution of x^q=1+1/x has norm one, since its three conjugates are x,1+1/x,1/(1+x). The image of u↦u^(q−1) in the cyclic group L^× is precisely the norm-one subgroup. Write x=u^q/u; the defining equation then gives Tr(u)=0. Therefore this equation has exactly (q²−1)/(q−1)=q+1 solutions. Translation x↦x+1 exchanges the two alternatives and their intersection consists of the c cube roots already described. Add the two endpoints to obtain the claimed formula.

**Independent check.** The C++ program implements binary finite-field arithmetic using a generator whose full period was checked separately in each degree. It evaluates the original power derivative for every input and compares its fiber size with the formula. All 169 legal (n,k) checked for 2≤n≤18 and 0≤k<n matched. Output columns n,k,t,l,d,fiber_size,reduction_word. This supports the ordinary argument; it is not a Lean receipt. No priority claim. Canonical all-even theorem remains unresolved.
