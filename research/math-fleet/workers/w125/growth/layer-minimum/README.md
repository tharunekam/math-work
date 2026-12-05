# The exact minimum digit transform at every decimal length

Let $T(n)=n(n+1)/2$. If $x$ has decimal digits $a_1,\ldots,a_L$, let $D(x)$ be the integer represented by $|a_1-a_2|,\ldots,|a_{L-1}-a_L|$. Set $D(x)=0$ for one-digit inputs. Let $M_L$ denote the least $D(T(n))$ among $L$-digit triangular inputs, including zero at length one.

**Theorem.** At every even length, at most **nine** candidate triangular numbers suffice to find $M_L$ and every attaining input. At every odd length $L\ge3$, at most **sixteen** suffice. At length one the four indices $0,1,2,3$ all attain zero.

## Algorithm

Write $R_b=b(10^L-1)/9$ for the $L$-digit repdigit with digit $b$. At $L=2s$ use $U=10^{s-1}$. At $L=2s-1\ge3$ use $U=15\cdot10^{s-2}$. Set $E=\lfloor(10U+9)/9\rfloor$.

For each $b=1,\ldots,9$, intersect the two integer intervals

$$[R_b-E,R_b+E]\quad\text{and}\quad[b10^{L-1},(b+1)10^{L-1}-1].$$

Integer square roots give the first and last triangular indices in their intersection. Evaluate the transform on these candidates and take the least value.

## Proof

Two explicit inputs supply the upper bound $M_L\le U$. At $L=2s$ take $u=10^s$ and $n=2(u-1)/3$. Then

$$T(n)=\frac{2u^2-u-1}{9}=\frac{2(u-1)}9u+\frac{u-1}9.$$

Its decimal word has $s$ copies of 2 followed by $s$ copies of 1, so $D(T(n))=10^{s-1}$. At $L=2s-1\ge3$ take $n=(u-1)/3$. Its triangle $(u^2+u-2)/18$ has $s-1$ copies of 5, a 6, and $s-1$ copies of 1. Its transform is $15\cdot10^{s-2}$.

Write the digits of $x$ from units to the top as $d_0=a,\ldots,d_{L-1}=b$. Decimal telescoping gives

$$9x+a-b10^L=\sum_{i=1}^{L-1}(d_{i-1}-d_i)10^i.$$

Its absolute value is at most $10 D(x)$. Since $9R_b=b(10^L-1)$, it follows that

$$9|x-R_b|\le10D(x)+|a-b|\le10D(x)+9.$$

Every minimizer therefore lies in the two indicated intervals for its leading digit. The two signed inequalities in this telescoping step also have an independent Lean kernel proof in W125's “SmallDigits” module.

Within the leading-$b$ range, successive triangular inputs are separated by more than $g_b=\sqrt{2b\,10^{L-1}}$, since $T(n+1)-T(n)=n+1>\sqrt{2T(n)}$. The repdigit interval has width $2E$.

At even length, put $t=10^{s-1}\ge1$. Then $U=t$, $g_b=\sqrt{20b}\,t$, and $2E\le38t/9<\sqrt{20}\,t$. Each of the nine intervals contains at most one triangle.

At odd length, put $t=10^{s-1}\ge10$. Then $U=3t/2$, $g_b=\sqrt{2b}\,t$ and

$$2E\le\frac{10}{3}t+2\le\frac{53}{15}t.$$

For $b=1$ this width is smaller than $3g_b$ and so admits at most three triangles. For $2\le b\le6$ it is smaller than $2g_b$, giving at most two each. For $7\le b\le9$ it is smaller than $g_b$, giving at most one each. Summing gives $3+5\cdot2+3=16$. ∎

## The 24-digit layer

Only **two** candidates reach the algorithm's intervals at length 24. The unique minimizer is $n=1054092553389$, for which

$$T(n)=555555555555597953969355,\qquad M_{24}=42242633620.$$

A separate decimal-prefix branch-and-bound obtained the same minimum by expanding 82 prefixes and directly evaluating 8072 triangular inputs. The minimum above concerns all triangular inputs. Membership in A087597 additionally requires the output to be triangular.

The replay compares every minimum and every tie against direct exhaustive search for lengths 1 through 10, then computes the requested length.

~~~sh
python3 minimum.py 24 --check-small
~~~

## Kernel-checked 24-digit minimum

“LayerMinimum24.lean” proves the lower bound for every natural index whose triangle has 24 digits, and proves that equality holds if and only if the index is 1054092553389. It constructs the decimal transform recursively from integer division and remainder, proves the telescoping inequality for all widths, reduces the 24-digit layer to the two surviving triangular indices inside Lean, and checks their exact values by kernel reduction.

The file checked successfully with the native Lean 4.33.1 release (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and warnings treated as errors. The universal theorem reports only “propext”, “Classical.choice”, and “Quot.sound”. The explicit attainment theorem reports no axioms.

~~~sh
lean -DwarningAsError=true LayerMinimum24.lean
~~~
