# Four 97-smooth inputs for coefficient differences two and four

Set $z=a(1+bx)/(b-a)$ for positive integral $a<b,x$. Here a supported input has only primes at most 97 in the reduced numerators and denominators of $z$ and $1+z$. For $b-a=2$ or $4$ and any distinct positive third coefficient $c\leq 10^{12}$, the table gives every model with at least four supported inputs. The same list is exhaustive for **unrestricted $c$** whenever $(c-a-b)/(ab)$ is a supported positive integer. No bound applies to $a,b,x$ in either statement.

| Coefficients | Supported inputs | Additional unrestricted inputs |
| --- | --- | --- |
| $(1,3,190)$ | 7, 8, 62, 120 | none |
| $(1,3,406)$ | 4, 8, 134, 506 | none |
| $(1,3,1609)$ | 7, 24, 535, 16280 | none |
| $(1,5,26)$ | 1, 4, 24, 97 | 17480760 |
| $(1,5,1481)$ | 7, 8, 39, 295 | none |
| $(1,5,372101)$ | 15, 304, 74419, 372099 | none |
| $(2,6,812)$ | 2, 4, 67, 253 | none |

The seventh chart follows from the second by doubling the input. On the other six primitive models the generic norm cover recovers every unrestricted positive input. The fifth mark on $(1,5,26)$ is a positive control for the support condition. The prime 113 divides its first factor $17480761$.

Write $z=p/q$ in lowest terms; then $q$ divides $b-a$. For $q=1$, the earlier Luca–Najman calculation supplies all 13,374 positive smooth neighbors. For $q=2$, the numerator is odd and $X=p+1$ is even, with $X^2-1=p(p+2)$. The largest possible even $X$ is 473599589105798, and the authors' table has 2,849 entries. [Luca and Najman](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf) · [Even solutions](https://web.math.pmf.unizg.hr/~fnajman/evensort.txt)

For $q=4$, the numerator is odd and $X=p+2$ satisfies $X^2-4=p(p+4)$. Najman's largest odd solution is 407479035814853. The author's corrected count is 2,845 odd positive solutions including $X=1$, hence 2,844 with $p>0$. [Najman](https://web.math.pmf.unizg.hr/~fnajman/smooth.pdf) · [Errata](https://web.math.pmf.unizg.hr/~fnajman/errata_smooth.txt) · [Corrected table](https://web.math.pmf.unizg.hr/~fnajman/rezminus4.html)

For $q=2$, write $X^2-DY^2=1$ with $D$ squarefree. It follows that $D\equiv3\bmod4$. Enumerate all squarefree products of the 25 primes in this congruence class and all positive norm-one Pell powers through the published maximum. This recovers all 2,849 positive numerators in 8,388,608 fields and 108,845,410 continued-fraction steps.

For $q=4$, write $X^2-DY^2=4$, where $X,Y$ are odd and $D\equiv5\bmod8$. Cubing $(X+Y\sqrt D)/2$ gives an integral norm-one unit with rational part $U=(X^3-3X)/2$ and radical coefficient $Y(X^2-1)/2$. Enumerating every positive integral Pell power through the cubic image of the published maximum therefore includes every candidate $U$. The verifier checks the inverse cubic in exact integers, then directly factors the two neighbors. It covers all 4,194,304 eligible squarefree products in 287,340,867 continued-fraction steps, finds 15,330 fundamental units inside the bound and examines 29,493 powers.

For $\Delta=b-a$, put $M=\Delta p/q$. Enumerate every divisor $a$ of $M$ and retain $b=a+\Delta$ exactly when $x=(M/a-1)/b$ is positive integral. Check both $M=a(1+bx)$ and $M+\Delta=b(1+ax)$. The smooth part of the curve equation then reduces to $1+cx=d_x y^2$, where $d_x$ is the squarefree kernel of $(1+ax)(1+bx)$. The regular input $h$ gives $c=a+b+abh$ outright. The bounded coefficient search enumerates every modular root of $d_xy^2\equiv1\bmod x$ through $d_xy^2\leq1+10^{12}x$. It holds out the three most frequent progressions and checks them for every surviving coefficient, since a curve with four distinct supported inputs must occur in a fourth progression.

| Difference | Candidate divisors | Coefficient pairs | Positive heights | Regular comparisons | Bounded coefficient events |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 2,117,299 | 1,187 | 37,535 | 67,174,165 | 36,729,125 |
| 4 | 2,992,868 | 1,264 | 38,355 | 60,293,797 | 40,009,045 |

A recursive Lucas certificate verifies all 22,557 distinct primes used in the 73,654 qualifying height occurrences. Section **Three supported inputs for the pair $(1,2)$** in the companion paper gives the stronger 47-smooth conclusion for that pair. [RegularDifferencesThrough63.md](./RegularDifferencesThrough63.md)

Run **node verify-gap-two-four.mjs** to regenerate the primitive numerator tables, the two projections, and the seven unrestricted positive input lists. The options **--source** and **--projection** also run those checks separately.
