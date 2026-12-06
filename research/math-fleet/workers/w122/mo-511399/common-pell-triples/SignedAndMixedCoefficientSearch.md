# Searching positive inputs on different coefficient orbits

The recurrence in CommonCoefficientOrbits.md gives two square factors at fixed inputs. This search tests triples of its coefficients, after dividing all three by their greatest common divisor. An original input is multiplied by that divisor in the primitive chart. Every reported additional mark was checked by an exact integer square root.

For the one-seed sector with first weight one, every $3\le s\le30000$ and each $k$ with $k^2\mid s^2-1$, $B=(s^2-1)/k^2\ge2$, $s\ge k+2$ was included. There were 81,784 sectors. The first three positive coefficients in each direction gave 1,635,680 triple occurrences. The distinct positive regular input $(c-a-b)/(ab)$ existed on 223,950 occurrences, including 142,166 outside the index pattern $(-1,1,2)$. At 14,002,615 further specified diagnostic heights the exact square tests produced 174 distinct four-mark triples. Each used the $(-1,1,2)$ pattern. This list comprises the 172 original quartic specializations in range and $(1,3,190)$ with inputs $7,8,62,120$ and $(1,110,5227531)$ with $4,360,528,47522$. No fifth appeared in those tests.

For the weighted sector put $h=r-ak$ and $q=(h^2-1)/(ak)$. We generated all $2\le h\le12000$, $1\le q\le48$, $1\le k\le32$ with $kq\mid h^2-1$ and $k\mid2h+q$. These give $a=(h^2-1)/(kq)$, $W=2h+q$, $b=a+W/k$, $r=ak+h$, $u=kq$, $v=k(W^2-4)/q$. Direct enumeration of reduced seeds on all 269,303 such sectors found 701 with a positive seed. Each had one positive seed as well as zero. A positive seed in this search lies below $a$, the smaller first neighbor of zero, as can also be checked directly from the enumerated fields.

From each seed we took three iterates in each direction and included the positive seed itself. The resulting 200,486 triple occurrences gave 1,642,381,312 primitive-chart square tests over all $1\le x\le8192$, in addition to the prescribed and regular marks. When at least three marks appeared we tested 11,321 further structured heights. Two different primitive triples attained four marks.

| Coefficients | Positive inputs |
|---|---|
| $(1,2,187)$ | $2,24,92,28560$ |
| $(2,3,1199)$ | $1,40,199,3960$ |

As a separate exact check, project the squarefree part $d$ of $1+cx$ on both models. Every prime dividing $d$ divides $(c-a)(c-b)$, since a second factor must carry that prime. For each of the resulting classes, enumerate the integer coefficient-two-factor Pell solutions with the bounded continued-fraction algorithm already used in pell-secant-orbits/switched-full-kernel.mjs. The 96 classes left 20 after the local checks. All 3,578 resulting projected candidates were tested on the third factor. The table gives every positive input $x\le10^{1200}$ for these two models. The interval and sparse tests on the larger collection have the separate ranges above. None of these calculations establishes a sixth input.
