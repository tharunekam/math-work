# A locally prescribed norm representative for class 308

Let $H,L$ be the primes above 2 of ramification indices 12 and 3 in the degree-15 base field. Use the previously verified quadratic extension $M=K(\sqrt A)$ and target $B'$. The stored pairs give a local center $c=c_x+c_y\sqrt A$ and a global element $z=u_x+u_y\sqrt A$. The replay verifies
\[
 N(z)=B'T_2,\qquad N(c)/B'\in K_H^{\times2},\qquad z/c=r_x+r_y\sqrt A
\]
with $v_H(r_x)=0$ and $v_H(r_y)=8$. To verify the local square, the replay checks even discrete logarithms in the 2-primary part of the unit group modulo $H^{25}$. Units equal to 1 modulo this ideal are squares by Hensel's lemma, since $25>2v_H(2)=24$. It also checks $v_H(T_2/(N(c)r_x^2/B')-1)=16$.

The relative quadratic discriminant of $K(\sqrt{T_2})/K$ has valuations 0 and 6 at $H,L$, respectively. Thus this representative eliminates ramification at the prime of ramification index 12. It still has thirteen odd valuation primes, the largest of norm 51913, and the full relative discriminant has absolute norm 150010311805886601743441527872. Finding an element $w_2\in M$ with $N(w_2)=T_2$ would give the original norm-$B$ element $z_0w_2/z$.

For discovery we solved the local norm congruence for $c$, imposed $v_H(r_y)\geq8$ on the integer lattice of the absolute prime above the previous oriented target, and reduced that lattice. At $H$ the order $\mathcal O_K[\sqrt A]$ has local index $2^3$ in the quadratic maximal order because the two discriminant valuations are 24 and 18. The extra depth-eight condition gives total index $2^{11}=2048$. The native field equalities and discriminant calculations in the replay verify the positive certificate independently of this selection. These coordinates solve the displayed intermediate equation. The class-308 coordinates and target pairing remain open.

## Replay

From the parent oriented directory with PARI/GP 2.17.2, run the following commands and require empty stderr.

    sha256sum -c dyadic/DYADIC_SHA256SUMS
    gp -fq -s 405M legendre.gp dyadic/verify.gp > /tmp/c6-dyadic-norm.txt
    cmp /tmp/c6-dyadic-norm.txt dyadic/receipt.txt
