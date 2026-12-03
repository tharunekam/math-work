# Independent review of the harmonic negative-budget bound

Reviewer: `/root/coordinator_adapter`. Repository: `tharunekam/open-math-agents` only.

**Verdict: PASS, no mathematical correction requested.** Bound source: `HARMONIC_NEGATIVE_BUDGET.md`, SHA256 `ef0d62847069e0ee7a37353fcf9a6312c99aa583c3a1d2fbadd9681f7a3dd2b0`; manifest `4d888f8acba7e16fa5d8f8c4de559e479535cd2b70d4a22057f634654c6537bf`. The parent source is the independently reviewed compensation proof `1461be3667626b6bde4ce2f35264d6e588fc73899e9f3901ead0228bac044474`. All bound bytes were checked. This is an ordinary proof review, with no additional numerical replay or Lean claim.

## 1. Normalization inherited from the dyadic identity

For \(n_k=2^ku\) and \(n=n_j\), dividing the parent's bound by \(3\cdot2^j\) gives the displayed endpoint weight one, interior weight \(n_k/(3n)\), and base term \(-uA_u/(3n)\). In particular, the factor \(u\) in the base term is required and is present. The loss to be bounded is exactly
\[
N_j+\frac1{3n}\sum_{k<j}n_kN_k.
\]

## 2. Independent coefficientwise derivation

Fix an even marked degree \(2\le N\le n/2\). At level \(k\), its only possible prime is \(p_k=n_k-N+1\). An actual odd upper-half prime entails \(N\le n_k/2\), so no earlier level than \(k_0=\min\{k:n_k\ge2N\}\) can contribute. Such a \(k_0\) exists because \(n_j=n\ge2N\).

Dropping the prime-indicator restrictions only increases this nonnegative coefficient. The endpoint is bounded by \(4/n^2\); each interior contribution is bounded by \(4/(3nn_k)\). Direct finite geometric summation, including \(k_0=j\), gives
\[
\begin{aligned}
c_{n,u}(N)
&\le\frac4{n^2}+\frac4{3n}
\left(\frac2{n_{k_0}}-\frac2n\right)\\
&=\frac8{3nn_{k_0}}+\frac4{3n^2}\\
&\le\frac4{3nN}+\frac4{3n^2}
\le\frac2{nN}.
\end{aligned}
\]
The final inequality is equivalent to \(n\ge2N\). Keeping the finite-sum subtraction \(-2/n\) is essential; replacing the finite geometric sum by an infinite one would lose the asserted constant. All coefficient signs allow multiplication by \(W_N^-\) and summation without additional hypotheses. At \(n=2\), the marked-degree sum is empty and the actual odd-prime loss is zero. Other empty interior sums are also covered.

Multiplying the resulting loss bound by \(3n\) produces the constant six in the accumulated sufficient inequality. Its inequality direction and all weights are correct. It remains a sufficient inequality to be proved, not a claimed estimate on the actual remainder or marked sequence.

## 3. Sharpness uses actual prime incidences

For an odd prime \(p\), set \(N=p-1\), \(n=2(p-1)\), \(u=\operatorname{oddpart}(n)\), and \(j=v_2(n)\). Then \(u\) is odd and \(n=2^ju\), as required. The marked degree \(N\) is even and equals \(n/2\). Every lower dyadic level is less than \(2N\), hence has zero coefficient for this marked degree. At the endpoint, the candidate prime is precisely \(p\), and it satisfies \(n/2<p\le n\). Therefore the actual operator coefficient, with its prime indicator retained, is exactly \(1/[p(p+1)]\).

Testing a nonnegative input supported at this one degree forces any universal constant \(C\) to satisfy
\[
C\ge\frac{2(p-1)^2}{p(p+1)}.
\]
These ratios approach two along odd primes. For an explicit inequality, their gap from two is \(2(3p-1)/[p(p+1)]<6/p\). Thus for any \(C<2\), an odd prime \(p>6/(2-C)\) violates the proposed smaller constant. Existence uses only the elementary infinitude of odd primes; no prime or coefficient scan is involved.

The sharpness statement is correctly restricted to the universal linear operator on arbitrary nonnegative inputs. It does not assert that the actual values \(W_{p-1}^-\) are positive, that the actual sequence realizes a concentrated input, or that two is sharp under additional structure on that sequence.

## 4. Scope

The addendum gives a sharp universal compression of the exact prime-indexed loss budget into one harmonic sum. It supplies neither positivity of the remainders nor the displayed global sufficient budget. The separate odd-base condition remains necessary for the proposed all-index use. The source explicitly distinguishes these obligations from its proved inequality. No frozen author files, prior results, remote state, or workflows were changed.
