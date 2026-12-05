# Counting empty starting phases in a cyclic Sidon set

Let S be a nonempty cyclic Sidon set modulo M. Write E(L) for the number of starting phases from which L consecutive sites miss S. For L+k < M and k ≥ 1, the inequality E(L) > k(k+1)/2 guarantees that S has an empty arc of length L+k. Translating its complement gives an integer Sidon set of size |S| in M−L−k consecutive sites.

List the cyclic gaps between successive marks and count each gap by its number e of empty sites. Different gaps have distinct e: equal lengths would give two ordered marked pairs with the same nonzero difference. A gap contributes max(e−L+1,0) starting phases. If all e < L+k, then each of L,L+1,…,L+k−1 occurs at most once and E(L) ≤ 1+2+⋯+k. For a singleton the unique gap has M−1 empty sites. For L=0 the identity counts M zero-length starting phases.

For k=1 one can avoid any cyclic ordering. If an avoiding phase t cannot extend at either end then t−1 and t+L must both be marks. Two such phases would yield two ordered marked pairs at difference L+1. The accompanying Lean module implements this argument.

In the Bose construction over F_q, with M=q²−1 and the trace-one affine line, E(L) is the number of nonzero field elements at which P_L(z)=∏_{0≤i<L}(1−Tr(gⁱz)) is nonzero. Choose integer exponents a_i and b_j. The matrix with entries Σ z^(a_i+b_j)P_L(z), summed over nonzero z, factors as two evaluation matrices separated by the diagonal matrix of the nonzero values of P_L. Its field rank is at most E(L). A rank exceeding k(k+1)/2 forces an interval gain of k further sites beyond L. This provides a sufficient test for longer arcs and makes no assertion that the requisite minors are always nonzero.
