# One dense fixed-color sum cloud gives a true interval and common affine rigidity

Let \(A\) be a finite set of integers with any finite coloring. In each nonempty color \(c\) write \(b_c=\min A_c\), and put \(d=\gcd\{a-b_c:a\in A_c\}\). If all colors are singletons there are no within-color restrictions. Otherwise \(d>0\); use normalized coordinates \(x_a=(a-b_c)/d\) and \(T=\max x_a\ge1\). Every color has a zero site, and one color \(c_*\) has both a zero site and a site at \(T\). Equality of normalized and original physical sums is equivalent whenever word color counts agree.

Assume that for **one fixed composition** of \(h\ge1\) colored slots the set \(S\) of distinct attainable normalized physical sums has \(|S|\ge\delta T\), where \(0<\delta\le1\). It suffices to have any subcollection of the sums of that composition, for instance only the squarefree ones. There need be no \(B_h\) hypothesis or growth information on previous prefixes. There is a constant \(H=H(h,\delta)\), independent of the number of colors, such that:

* One fixed composition of at most \(H-2\) genuine sites realizes a translate of the **whole integer interval** \([0,T]\). Repeats in these buffer words are allowed.
* All color-balanced exact physical equalities of length at most \(H\) present the full abelian group on these sites: every marking \(f\) into **any abelian group** preserving them is \(f(a)=f(b_c)+x_a v\) with one common \(v\). The universal group is torsion-free, with one generator per nonempty color and one displacement generator.
* For any marking into a real normed vector space and \(J\ge H\), let \(E_J\) be the supremum norm of its discrepancies on all true color-balanced equalities of length at most \(J\). Let \(v_*=f(a_*)-f(b_{c_*})\), where \(x_{a_*}=T\). Then uniformly
\[
        \left\|f(a)-f(b_c)-\frac{x_a}{T}v_*\right\|
              \le \frac{E_J}{\lfloor J/H\rfloor}.
\]
No bound on the size of \(f\), and no scalar, smoothness or additivity assumption, is required.

For ordinary \(n\)-site \(B_h\) blocks of diameter at most \(Dn^h\) and at most \(q\) colors, a largest class has at least \(n/q\) sites. Its physically distinct \(h\)-multisets give a cloud with \(\delta\ge\min(1,1/(Dq^h h!))\), since \(T\le Dn^h\). The conclusions therefore apply at a **single terminal diameter** even when that block fails all earlier price cutoffs. The earlier [true interval basis and rigidity theorem](TrueIntervalBasisAndFreimanRigidity.md) gives the uncolored all-prefix case and a common positive buffer for its uncolored replacement paths. The argument here uses one density assumption, accommodates arbitrary color offsets, and permits the detecting cloud to use a composition that omits most of the colors. It does not claim common positive replacement paths for arbitrary long mixed words with the same fixed buffer.

## Positive addition in one cyclic quotient

Work in \(\mathbb Z/T\mathbb Z\); when \(T=1\) this is the trivial group. Fix \(s_0\in S\). Put \(U=(S-s_0)\bmod T\), and let \(G=\langle U\rangle\) have index \(g\). As \(S\subset[0,hT]\), at most \(h+1\) members of \(S\) yield each residue, so \(|U|\ge\delta T/(h+1)\) and \(g\le(h+1)/\delta\). Write \(k=\lceil2(h+1)/\delta\rceil+1\). Then \(kU=G\).

Indeed if the \(k\)-sumset is proper, quotient by its stabilizer inside \(G\). This quotient has order \(m\) and the image of \(U\) meets \(l\ge2\) elements (since \(U\) contains zero and generates \(G\)). Repeated [Kneser's addition theorem](https://www.sfu.ca/~mdevos/notes/misc/kneser.pdf) on the aperiodic sumset gives \(k(l-1)+1\le m-1\). Here \(l/m\ge|U|/|G|\ge\delta/(h+1)\), so \(k\le2m/l\le2(h+1)/\delta\), a contradiction. The stabilizers of intermediate sums are subgroups of that of the final sum, which justifies the repeated aperiodic bound.

Now work in the quotient of order \(g\), equivalently reduce the integer coordinates modulo \(g\). All the normalized sites together generate it, because the gcd of all \(x_a\) is one. For each residue \(z\bmod g\) choose a word in actual normalized sites of length at most \(g-1\) summing to \(z\) modulo \(g\). Such *positive* words come from shortest directed paths from zero in this finite group. Pool all of their slots, at most \(g(g-1)\) in total. To realize one prescribed residue, use its chosen word in its own slots and the zero site of the correct color in every other slot. This gives a fixed positive composition independent of the selected residue. In particular no assumption that the detecting cloud itself generates all residue classes is hidden here.

Combine these residue words with \(k\) words from \(S\). Their possible sums modulo \(T\) cover every residue: the \(k\) words alone fill \(ks_0+G\), while the other slots cover the quotient. Let \(\ell=kh+P\) where \(P\le g(g-1)\) is the number of pooled slots. For each \(r\in[0,T-1]\) choose such a word of ordinary sum \(r+j_rT\). Its sites lie in \([0,T]\), so \(0\le j_r\le\ell\). Add \(\ell-j_r\) copies of \(T\) and \(j_r\) copies of zero in the same spanning color \(c_*\). The resulting word \(B_r\) has a common composition of length \(2\ell\) and normalized sum \(\ell T+r\). Adding one further zero or \(T\) also covers the closed interval through \(\ell T+T\) at one fixed composition. For example a uniform \(H\) is \(2[kh+\lceil(h+1)/\delta\rceil^2]+3\).

## The carry identities recover a single exact generator

Let \(F_r\) denote the mark sum of \(B_r\). If \(a\) has color \(c\), for each residue \(r\) put \(r'= (r+x_a)\bmod T\) and \(e=\lfloor(r+x_a)/T\rfloor\in\{0,1\}\). The words
\[
       B_r+[a]+[0_{c_*}],\qquad
       B_{r'}+[0_c]+[(eT)_{c_*}]
\]
have equal actual physical sum and color counts. Their common length is \(2\ell+2\le H\). The separate spare spanning-color slot is needed when \(c\ne c_*\).

For an exact abelian marking define \(L(s)=F_{s\bmod T}-F_0+\lfloor s/T\rfloor v_*\) on all \(s\in\mathbb Z\). These identities give \(L(s+x_a)=L(s)+f(a)-f(b_c)\) for every \(s,a\), including negative \(s\). The admissible steps generate \(\mathbb Z\), so \(L\) is additive: combining and reversing steps shows \(L(s+m)-L(s)=L(m)\) for all integers \(m\). Take \(v=L(1)\). Then \(f(a)-f(b_c)=x_a v\). Conversely these affine markings plainly preserve the comparisons. Applying both directions to the universal marking gives precisely the free group on the color origins and unit displacement; \(\gcd\{x_a\}=1\) ensures the physical images generate that entire group.

For a normed-space marking, repeating each displayed relation \(\lfloor J/H\rfloor\) times bounds its individual error by \(E_J/\lfloor J/H\rfloor\). Average its signed error over \(0\le r<T\). The \(F_{r'}-F_r\) sum vanishes because \(r\mapsto r'\) permutes the residues, and exactly \(x_a\) carries equal one. The norm of the average gives the claimed estimate. For nonzero tolerated noise the order \(1/J\) cannot generally be improved: on \(\{0,1,2\}\) of one color use weights \(0,1/(2J),0\). Every comparison of length at most \(J\) has discrepancy at most \(1/2\), while the middle site deviates from endpoint interpolation by \(1/(2J)\).

The adjacent native program takes all two-color integer sets from \([0,7]\), normalizes by the actual within-color gcd, removes duplicate normalized inputs, and checks all three two-word source compositions (including repeated colors). It checked 2,034 normalized rows and 6,102 source patterns; 764 required the quotient-residue correction, and the largest actual carry-test arity was 44. This is an exhaustive small regression on the integral construction, independent of Kneser's general theorem.