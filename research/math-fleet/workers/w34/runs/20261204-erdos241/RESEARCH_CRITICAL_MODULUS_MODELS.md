# Restricted critical-modulus moment models

Date: 2026-12-04  
Worker: w34 / Erdos241.erdos_241  
Status: written probabilistic argument; not a Lean theorem.  
Purpose: identify exactly which information is lost by the current modular second/fourth-moment relaxation. This is not a construction of B3 sets.

## 1. Definitions and statement

For a finite integer set A of cardinality m and a positive integer Q, write
\[
 m_r=|\{a\in A:a\equiv r\pmod Q\}|,\quad
 \rho_r=m_r/m,
\]
\[
 E_2(\rho)=\sum_r\rho_r^2,\qquad
 E_4(\rho)=\sum_s(\rho*\rho)(s)^2,
\]
and
\[
 E_Q(A)=\#\{(a,b,c,d)\in A^4:a+b\equiv c+d\pmod Q\}
       =m^4E_4(\rho).
\]

Fix Lambda>0 and finitely many positive real constants theta_1,...,theta_k. Put
\[
 N_m=\lfloor m^3/\Lambda\rfloor
\]
and choose odd integers Q_{j,m} satisfying Q_{j,m}/m^2 -> theta_j.

There are deterministic m-point integer sets A_m in [1,N_m], along a sequence with m->infinity, for which the following limits hold simultaneously for every prescribed j:

\[
 mE_2(\rho^{Q_{j,m}})\longrightarrow1,
 \qquad
 m^2E_4(\rho^{Q_{j,m}})\longrightarrow2+\frac1{\theta_j}.
\]

The spatial empirical measures tend weakly to uniform measure on [0,1]. For every fixed modulus q included in a prescribed finite collection, the residue proportions tend to the uniform vector on Z/qZ.

By a diagonal choice, a subsequence can satisfy all these limits for any countable prescribed list of theta_j and all fixed positive integer moduli. This does not assert uniformity over moduli selected adaptively after seeing A_m.

The construction does not enforce B3 or the exact sixth-energy identity. One can additionally make every set explicitly non-B3, while preserving all the limits, by adjoining the fixed progression {1,2,3}; this changes the cardinality by at most three.

## 2. Random construction and distinctness

Sample X_1,...,X_m independently and uniformly from [1,N_m]. Since
\[
 \mathbb P(X_i=X_j\text{ for some }i\ne j)
 \le \binom m2/N_m=O(1/m),
\]
the sample is a set of m distinct integers with probability tending to one.

Fix one of the moduli Q=Q_{j,m}. Its residue distribution p satisfies
\[
 p_r=\frac{1+\epsilon_r}{Q},\qquad
 |\epsilon_r|\le\delta:=Q/N_m=O(1/m).
\]
All constants below may depend on the fixed positive Lambda and theta_j, but not on m.

## 3. Second residue moment

Let C count unordered pairs of sample indices with equal residues. Then
\[
 \sum_rm_r^2=m+2C.
\]
Furthermore
\[
 \mathbb E C=\binom m2\sum_rp_r^2=O(m^2/Q)=O(1).
\]
Markov's inequality implies C/m ->0 in probability. Therefore
\[
 mE_2(\rho)=\frac{m+2C}{m}\longrightarrow1
\]
in probability.

## 4. Fourth residue moment

Count E_Q through ordered index quadruples. There are exactly 2m^2-m trivial index matchings: i=k,j=l or i=l,j=k, subtracting the all-equal overlap.

A nontrivial index pattern with at most three distinct indices has a nonzero congruence whose coefficients lie in {+-1,+-2}. Because Q is odd, it has a unit coefficient. Its probability is O(1/Q). There are O(m^3) such patterns, so their total expected contribution is O(m^3/Q)=O(m). After division by m^2, this contribution tends to zero in probability.

Let T count ordered quadruples of four distinct indices satisfying
\[
 X_i+X_j-X_k-X_l\equiv0\pmod Q.
\]
For a uniform residue distribution, each event has probability exactly1/Q. The pointwise comparison p_r=(1+O(delta))/Q therefore gives
\[
 \mathbb E T=\frac{(m)_4}{Q}(1+O(\delta))
            \sim\frac{m^4}{Q}.
\]

### 4.1. Rank calculation for pairs of events

Each event has a coefficient vector with four nonzero entries, two +1 and two -1.

If two such coefficient vectors are not equal up to sign, their two rows have a 2-by-2 minor equal to +-1 or +-2:

- If their supports differ, a column occurring in only one support, together with an appropriate column from the other row, yields a minor +-1.
- If the supports agree but the rows are not proportional, two columns with different sign ratios yield a minor +-2.

Since Q is odd, that minor is invertible modulo Q. Thus the two equations, under independent uniform residues, have joint probability exactly1/Q^2.

If the corresponding index supports overlap, at most seven independent sample variables occur. Replacing their uniform residue laws by p changes this joint probability by a relative O(delta). The individual event probabilities also change by relative O(delta), so the covariance of any nonproportional overlapping pair is O(delta/Q^2).

Pairs with disjoint index supports are independent exactly, even for the nonuniform distribution p. Pairs with proportional coefficient vectors number O(m^4), and their covariance is O(1/Q). Nonproportional overlapping pairs number O(m^7). Consequently
\[
 \operatorname{Var}(T)
 =O\left(\frac{m^4}{Q}+\frac{\delta m^7}{Q^2}\right)
 =O(m^2).
\]

Chebyshev's inequality gives
\[
 T/m^2\longrightarrow1/\theta_j
\]
in probability. Including the trivial matchings and the negligible repeated-index contribution yields
\[
 E_Q(A)/m^2\longrightarrow2+1/\theta_j.
\]
Equivalently,
\[
 m^2E_4(\rho)\longrightarrow2+1/\theta_j.
\]

The conditioning that all sampled integers are distinct is harmless, because that event has probability tending to one.

## 5. Simultaneous and countable scope

The preceding limits hold in probability separately for each fixed j, so a finite union gives simultaneous control for any finite prescribed list of critical moduli.

For a fixed modulus q, the elementary law of large numbers gives convergence of its residue vector to uniformity. The normalized integer samples X_i/N_m have limiting uniform distribution on [0,1], and empirical averages of every fixed continuous test function converge in probability to its uniform integral.

Choose a countable dense family of continuous test functions on [0,1], enumerate the fixed moduli, and enumerate any countable prescribed list of positive theta values. For the first K requirements, choose m large enough that all required approximations hold simultaneously with positive probability. Choosing one realization and increasing K gives a deterministic diagonal subsequence.

This construction supplies simultaneous compatibility across prescribed growing moduli. It does not prove a uniform statement over all Q in a growing range, and it does not address a modulus chosen as a function of the realized set.

### 5.1. Making the model explicitly non-B3

Adjoin {1,2,3}. Then 1+1+3=1+2+2 is a forbidden equality of different three-element multisets.

This bounded modification preserves every stated limit. To see the energy claim without a special concentration estimate, use the norm identities
\[
 E_Q(A)^{1/4}
 =\left(\frac1Q\sum_\chi|\widehat{1_A}(\chi)|^4\right)^{1/4},
 \qquad
 \left(\sum_rm_r^2\right)^{1/2}=\|m_\bullet\|_2.
\]
Adding at most three point masses changes each norm by at most three, by Minkowski. In the present regime E_Q(A)=Theta(m^2) and sum m_r^2=Theta(m), so the corresponding energy changes are O(m^{3/2})=o(m^2) and O(sqrt(m))=o(m), respectively. The new cardinality is m+O(1), and all other limits are unchanged.

No exact B3 sixth-energy assertion is made for this model. In particular, it is not a counterexample to Erdos241.

## 6. Why the current finite modular energy inequality allows this model

Let c_* be the minimum unit-interval autoconvolution energy. The elementary bounds are 1/2<=c_*<=2/3.

The previously derived finite smoothing inequality is
\[
 c_*\frac{m^3Q}{N+H}E_4(\rho)
 \le2+\frac{2Qm(2m-3)}{3H}E_2(\rho),
\]
where H is a positive integer multiple of Q.

At the critical scale Q~theta m^2, N~m^3/Lambda, and H~hN with theta,h>0 fixed, the model moments turn this into
\[
 \frac{c_*\Lambda(1+2\theta)}{1+h}
 \le2+\frac43\frac{\theta\Lambda}{h}.
\]
This holds for all theta,h>0 whenever Lambda<=2/c_*:

- The constant term is bounded by2 because c_*Lambda<=2.
- The theta term is bounded by the corresponding self-term since
  \[
  2c_*h\le\frac43(1+h),
  \]
  which follows from c_*<=2/3.

Thus these modular second/fourth moments, even considered at any prescribed collection of critical scales, do not force Lambda<=1.

At Lambda=8/3, the uniform spatial probability measure also obeys the continuum signed-triple cap. Its signed-triple density is
\[
 h(x)=
 \begin{cases}
 (x+1)^2/2,&-1\le x\le0,\\
 3/4-(x-1/2)^2,&0\le x\le1,\\
 (2-x)^2/2,&1\le x\le2,\\
 0,&\text{otherwise}.
 \end{cases}
\]
Its maximum is3/4, so Lambda h<=2. The formulas agree at0 and1. Uniform fixed-modulus residue profiles also make all fixed prime-occupancy product factors equal to1.

The model is therefore feasible for these projected limiting constraints at a density strictly above one. It fails to supply the exact discrete B3 condition. Any successful further argument must use additional compatibility, such as exact sixth energy, the Boolean Fourier factor, or simultaneous signed-representation structure, rather than only these two modular moments and the continuum profile cap.
