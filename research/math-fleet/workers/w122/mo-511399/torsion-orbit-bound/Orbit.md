# Distinct positive integral inputs occupy distinct two-torsion orbits

Let a nonsingular split cubic have rational branch abscissas $e_1,e_2,e_3,\infty$. Consider a branch pole and an affine normalization $v=o+hx$ in which the three slopes $h/(o-e_i)$ are positive integers. Distinct positive integral inputs lie in distinct orbits of the group of translations by the four rational points of order dividing two on the abscissa line. Elliptic negation fixes every abscissa.

After simultaneously changing the signs of the chart coordinates if necessary, take $h>0$. Write $L=\min e_i$ and $H=\max e_i$. Positivity gives $o>H$, and integrality of the slope associated with $L$ gives $h\ge o-L>H-L$. Hence for any positive integer $x$,
$$
 v-H=(o-H)+hx>H-L.
$$
Translation by the nontrivial two-torsion point at any root $e$, with the remaining finite roots $f,g$, sends $v$ to $w$ satisfying
$$
 (v-e)(w-e)=(e-f)(e-g).
$$
This follows by the chord through $(e,0)$; explicitly the partner is $e+(e-f)(e-g)/(v-e)$. If $v,w$ were both positive integral marks in the normalized chart, the left side would exceed $(H-L)^2$, whereas the absolute value of the right side is at most $(H-L)^2$. A branch pole itself cannot be a positive integral mark. The three nonidentity permutations of the four branch points induced by translation are exactly the three double transpositions. Conjugation by a permutation of the branch points preserves this subgroup, so the assertion applies with any branch pole.

For the Sadowski triple $(1,b,c)$, $b=12t+7, c=12t^2+19t+8=(t+1)b+1$. The monic model has $U=bcx$ and roots $-b,-c,-bc$. The marks $x=0$ and $x=t$ obey
$$
 (bct+b)b=(c-b)(bc-b).
$$
Thus they are in the same orbit, under the translation at $-b$. The six named abscissas $0,t,4t+1,(21t+13\pm3s)/2,(16t^2+20t+5)(144t^3+276t^2+157t+24)$, with $s^2=33t^2+46t+17$, use at most five orbits. For every nonsingular rational specialization, no transform of these marked abscissas, even after adding every two-torsion translate, can produce six positive integral inputs. The argument applies to positive and negative parameters. Further Mordell–Weil sums can supply additional orbits.

The reflected triple $(c-b,c-1,c)$ has explicit units in two quadratic pair fields. With $D=c(c-1)$, $(2c-1)^2-4D=1$. For the other pair,
$$
 (96t^3+176t^2+102t+17)^2-c(c-b)(8t+6)^2=1.
$$
At $t=9932$, the second unit in the order $\mathbf Z[\sqrt{c(c-b)}]$ is $94072249401433+79462\sqrt{1401535407707234652}$.

Lean 4.33.1 checks the rational inequalities, the cleared translation relation between the two named marks, the parameter identity, and the reflected unit identity. The geometric argument identifying the chord involution and conjugating the branch permutations is given above. The independent review checked both signs of the scale, the pole case, and this scope. The 41 negative Pell specializations in the accompanying census provide a finite cross-check.
