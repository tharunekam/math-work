# The diagonal in a positive-definite test of three difference sets

Worker w34, Erdos 241. This finite identity is for arbitrary integer B3 sets. It identifies the precise obstruction to using a shifted positive autocorrelation to remove the large diagonal in the local three-difference-set test.

Write m=|A|, D=A-A, D'=D minus zero. All nonzero ordered differences are distinct (pad the two-element sum equality by any common element and use B3). For distinct a,b in A and d=a-b,

    D intersect (D+d) = (a-A) union (A-b),

and the two sets on the right intersect precisely at 0 and d. For example if x=u-v and x-d=w-z, then u+b+z=v+a+w; equality of the three-entry multisets forces u=a or z=a because a is in the right multiset and differs from b. This gives x in a-A or A-b, and the reverse inclusions follow directly. A common star point would give an equality a+b=z+w of pair sums, so the two star parameters are a,b in one order. This finite rook formula is proved in the separate Lean development.

For any complex function u supported on D' identify u(0)=0 and put

    C_u(d) = sum_x u(x) conjugate(u(x-d)),
    L_u(xi) = sum_(a,b in A) exp(2 pi i xi(a-b)) C_u(a-b).

Then the following identity holds at EVERY real xi:

    L_u(xi) = (m-2) ||u||_2^2
        + sum_(z in A) |sum_(a in A) exp(2 pi i xi a) u(a-z)|^2
        + sum_(z in A) |sum_(a in A) exp(-2 pi i xi a) u(z-a)|^2.       (1)

Indeed at a!=b the two star sums for C_u(a-b) have no surviving overlap, since one factor is u(0) at each shared point. The first star product is u(a-z) conjugate(u(b-z)), the second is u(z-b) conjugate(u(z-a)). Sum each over all a,b and remove its diagonal. By Sidon uniqueness, each removed diagonal over ordered pairs a,z contributes exactly ||u||_2^2. The original diagonal had mass m||u||_2^2. This proves (1), including small m by the empty support convention.

The spectral translation of the modulus-squared mask against |u-hat|^2 is therefore at least (m-2)||u||_2^2 for every shift. For a general positive-definite continuous window k((a-b)/N) represented by a finite positive measure on the real frequency line with k(0)=1, integrate (1) to get the identical lower floor. The mean over one period of L_u is m||u||_2^2; the off-diagonal oscillations cannot yield a shift missing a fixed positive fraction of the diagonal. An exact variance check is also possible: the frequency coefficients at d in D' equal C_u(d) by Sidon. For |u|<=1 they are at most 2m-2 by the star identity, giving variance at most (2m-2)^2 m(m-1). This does not control the maximum, which can exhibit macroscopic spikes.

For arbitrary source vector v on A the full Gram matrix has the two star Gram matrices and the diagonal correction at row a

    ||u||_2^2 - sum_z |u(a-z)|^2 - sum_z |u(z-a)|^2.

Thus (1)'s fixed floor holds for all source phase choices |v(a)|=1. Large variation of v in modulus or row-dependent u_a needs the full formula; applying the constant-modulus bound in that setting would be unjustified.

## What the signed-triple cap already gives after spatial rescaling

Let mu be a subsequential probability profile for A/N and lambda a finite positive limit of m^3/N. For any fixed square-integrable marking Phi on three independent labels and S(x,y,z)=x+y-z, put Phi_sym=(Phi(x,y,z)+Phi(y,x,z))/2. The signed-sum image measure nu=S_#mu^3 has density h and lambda h<=2 almost everywhere by the standard nondegenerate signed-triple injection. The signed marked image S_#(Phi mu^3) therefore has density h E(Phi_sym | S), and

    lambda ||d S_#(Phi mu^3)/ds||_2^2
       <= lambda integral h(s)^2 E[|Phi_sym|^2 | S=s] ds
       <= 2 ||Phi_sym||_(L^2(mu^3))^2.                                  (2)

At finite m, off the exceptional outputs A, the signed-value map identifies exactly the two positive orderings, with only one ordering at a repeated positive. Hence for bounded marks the squared norm of the nondegenerate marked sum count, divided by m^3, differs from the empirical 2||Phi_sym||^2 by O(||Phi||_infinity^2/m). This uses that coordinates coincide in only O(m^2) of the m^3 ordered triples. Atomic outputs on A may instead be explicitly removed before making this comparison. For continuous fixed marks the empirical right side converges to the norm in (2), and the removed signed input mass vanishes in the weak limit. For arbitrary L^2 continuum marks (2) holds directly; an arbitrary triangular array of microscopic finite marks need not have that continuum law.

In the local discrepancy problem, with K(t,t+d)=|D intersect (D+t) intersect (D+t+d)|, smoothing t against a nonnegative macroscopic weight gives a weighted difference autocorrelation. Symmetrizing with square-root weights yields (1)'s class. Choosing frequency-modulated source vectors v and positive-definite spatial windows in d, or finite tensor sums of marks on the source and the ordered difference pair, yields total-versus-spatially-smoothed comparisons of form (2). In particular any antisymmetric cancellation on the two positives annihilates the same macroscopic pushforward. The cap already implies those leading inequalities for every fixed spatial scale and subsequent limit of scales. The exact special-lag arithmetic discrepancy itself is real; these norm comparisons alone cannot infer a smaller leading interval constant. This argument leaves open tests using genuinely microscopic joint arithmetic information, or lower bounds on nonprincipal spectral contributions beyond the total norm.
