# Positive-surplus occupancy moments satisfying every continuous Fourier cut

This ordinary proof tests the strength of the difference-count optimization proposed in phase-averaged-occupancy-fourier-cut.md. Its input is the existing positive-surplus vector of difference means R. It supplies compatible second moments Q of genuine Boolean occupancy indicators which satisfy every continuous-frequency missing-difference Fourier row. The constructed count variables do not assert the existence of site indicators realizing them as differences.

## 1. Input data

Use the parameters and genuine degree-two site moments in weighted-forbidden-fourth-comparison.md. In particular k=np, n=2N, k is even, and along the chosen sequence

k-sqrt(n)>n^(1/4)/(4sqrt(K)),  K=2^20.

Every difference mean lies strictly between zero and one. The exact integer parity totals are

sum_(e odd) R_e=(k/2)^2,
sum_(e even)R_e=2 binom(k/2,2).

They follow from the fixed number k/2 of selected sites of each color in the underlying genuine block law. That same law has site covariance C with kernel the two color-constant directions and

C >=p(1-p)Pi/8,

where Pi projects off those directions. This inequality extends to complex vectors by applying it to real and imaginary parts.

## 2. Fixed-size rounding with nonpositive pair covariances

For each parity of positive difference labels, start with its prescribed rational marginal vector x=(R_e). Its entries are in [0,1] and its sum is an integer.

While two coordinates x_i,x_j are fractional, put

a=min(1-x_i,x_j), b=min(x_i,1-x_j).

With probability b/(a+b) replace the vector by x+a(e_i-e_j), and otherwise replace it by x-b(e_i-e_j). Each step preserves the coordinate sum exactly, every coordinate in conditional expectation, and decreases the number of fractional entries by at least one. A single fractional entry cannot remain because the total is integral.

For any distinct coordinate pair, its product is unchanged in conditional expectation if neither or just one coordinate was updated. If both were updated the product decreases in conditional expectation by the variance of the signed transfer. Thus the final Boolean vector Z has

E Z_e=R_e,   E Z_e Z_f<=R_e R_f for e!=f.

Round the two parity classes independently. The resulting joint law is finite and rational. Define Q_ef=E[Z_e Z_f]. It satisfies the exact fixed-cardinality and parity count identities, Q_ee=R_e, entrywise probability inequalities and a positive semidefinite occupancy Gram matrix. In fact all Boolean count-only moment constraints that follow from a genuine occupancy distribution hold.

For any d let R^(d)_e=E[Z_e | Z_d=0]. This event has positive probability. Negative pair correlation gives R^(d)_e>=R_e for e!=d within the same parity. The opposite parity is unchanged by independence. At d the marginal drops from R_d to zero. The fixed parity total forces the other increases to sum to R_d, so

sum_e |R^(d)_e-R_e|=2R_d<=2,                                (1)

and the signed change sums to zero within each parity separately.

## 3. An unconditional spectral lower bound

For real theta put v_i=exp(i theta i) and delta=dist(theta,pi Z), with 0<=delta<=pi/2. The genuine site law and its covariance give

W(theta)=k+2sum_e R_e cos(e theta)
        =E |sum_i X_i v_i|^2
        >=[np(1-p)/8][1-|sin(N delta)/(N sin delta)|^2],     (2)

with the ratio defined by continuity at zero. The bracket is exactly the fraction of the squared vector norm perpendicular to the two parity constants.

Uniformly in theta,

1-|sin(N delta)/(N sin delta)|^2
 >= (1/2048) min(1,(n delta)^2).                             (3)

For N delta<=2, write the left side as

(2/N^2)sum_(h=1)^(N-1)(N-h)[1-cos(2delta h)].

Restrict to N/8<=h<=N/4, using that N is divisible by eight. On this range 2delta h<=1, so 1-cos(2delta h)>=delta^2 h^2. There are at least N/8 terms, each N-h>=3N/4 and h>=N/8. The bound is therefore at least 3(N delta)^2/1024. This implies (3) since n=2N.

For N delta>=2, sin delta>=2delta/pi gives |sin(N delta)/(N sin delta)|<=pi/4. The resulting positive absolute gap is larger than 1/2048. This proves (3) throughout.

## 4. Every conditional Fourier profile stays nonnegative

Let theta_0 be a nearest multiple of pi to theta. Since both parity totals are preserved,

sum_e (R^(d)_e-R_e)cos(e theta_0)=0.

Because cos(e theta_0)=plus or minus one and sin(e theta_0)=0,

|cos(e theta)-cos(e theta_0)| <= min(2,(n delta)^2/2).

Together with (1) this yields

|2sum_e (R^(d)_e-R_e)cos(e theta)|
 <= 8 min(1,(n delta)^2).                                   (4)

By (2)-(3), the unconditional profile is at least

[k(1-p)/16384] min(1,(n delta)^2).

The parameters give k(1-p)>131072. The conditional profile W^(d)(theta)=k+2sum_e R^(d)_e cos(e theta) is consequently nonnegative for every real theta. At the exact multiples of pi the perturbation vanishes identically. In particular the even/odd fixed totals preserve the zero at theta=pi.

Multiplying by 1-R_d proves every required row:

k(1-R_d)+2sum_e cos(e theta)(R_e-Q_de)>=0
for every d and every real theta.                             (5)

This includes every cyclic grid and hence all common full-translation Parseval averages formed from nonnegative profile weights.

The completed site fourth moments supplied a particular Q violating such a row. The rounding above supplies a different Q with the same R that satisfies all rows. An optimization retaining only first and second difference-count moments, their Boolean and separate parity totals, and these Fourier rows admits the positive surplus. Any proof seeking a stronger upper bound from this direction needs further coupling between the difference counts and the spatial or order structure of their endpoint pairs.

verify_occupancy_fourier_cuts.py checks the dependent rounding exactly on a six-coordinate rational example, including each pair covariance and every conditional distance (1). Equations (2)-(5) are the symbolic uniform argument for the infinite parameter sequence. This is an ordinary research result and has not been formalized in Lean.
