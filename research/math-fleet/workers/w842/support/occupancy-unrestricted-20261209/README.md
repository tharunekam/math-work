# Unrestricted sharp occupancy tail comparison by symmetric pairing

Claim: fbe158c1276e81fe51194841a08eec0a17f2bf8c. Pinned predecessor: ca856b1fd8b40b005605b6b7bb20b716a1472502, PR #790. This is a separate support refinement, not new graph-coloring coverage or a registered proof. Original constructions are credited to Stacey, Weidl, Ranđelović, @ordinarybob and the W842 contributors.

## Theorem
For every pair of positive integers E,r, with no restriction r <= 7E-5, put B_j=5r+7E-6+j for j=1,...,6. For x>0 define L(x)=log(1+r/x), J_j(x)=log(1+r/(6x+B_j)), and H(x)=3 sum_j J_j(x)/L(x). Then H is strictly increasing from 0 to 3, so the exact sharp-pattern inequality

x^2 prod_j(6x+B_j+r)^3 >= (x+r)^2 prod_j(6x+B_j)^3

has exactly one positive-real boundary. For integer q>=E+r and x=q-E+1-r it follows that binary search for the first nonnegative exact product difference yields the optimal threshold for all larger q. A negative evaluation just below the threshold proves minimality when it belongs to the domain.

## Proof (no differentiation or polynomial coefficients)
Set u=x+r/2 and d=s-r/2. Pair s and r-s in L(x)=integral_0^r ds/(x+s). Then
u [1/(x+s)+1/(x+r-s)] = 2u^2/(u^2-d^2).
For y>x put v=y+r/2. Since |d|<=r/2<u<v, all denominators are positive. The exact identity
u^2(v^2-d^2)-v^2(u^2-d^2)=(v^2-u^2)d^2 >= 0
shows that the paired integrand decreases after scaling by u (strict except at d=0). Integration, using invariance under s -> r-s, gives (y+r/2)L(y) <= (x+r/2)L(x).

On the other hand J_j(x)=(1/6) integral_0^r dt/(x+(B_j+t)/6). The scaled integrand is u/(u+a) with a=(B_j+t)/6-r/2. Since E>=1, j>=1 and t>=0, B_j>=5r+2, so a>0. The identity
v(u+a)-u(v+a)=(v-u)a>0
proves that (y+r/2)J_j(y)>(x+r/2)J_j(x). The denominator scaled L is positive and nonincreasing, hence each J_j/L is strictly increasing. The proof actually needs only B_j>=3r (the strict inequality holds on the interior in the equality case).

Continuity and endpoint limits follow as in the predecessor: L diverges at zero while J_j remains bounded; xL tends to r and xJ_j tends to r/6 as x tends to infinity by endpoint integral bounds. Therefore H tends to 0 and 3, respectively. Exponentiating H>=2 gives the product inequality. Substituting M=6q+E and N=q-E+1 identifies it with the predecessor's exact extremal occupancy comparison. No variable-weight or probability bound is asserted here.

## Verification
Run node verify.mjs. Exact BigInt binary search and rational cross multiplication, no floating logarithms. This is regression evidence; the pairing proof supplies the unrestricted infinite tail. Compare E=74, r=1..214 to the predecessor's aggregate reduction 36120. The 3072 abstract rows use E=1,2,74, r=1..1024. See replay.json. PairingAlgebra.lean is an uncompiled algebra-only candidate, not a formalization of the integrals. Independent review and native checking remain required.
