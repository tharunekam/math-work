# Filz prime circles — audit of the prime supply and the descent

I found no mathematical gap in the prime supply, its transition at the finite cutoff, or the bounds used to descend. The finite part uses explicit prime tuples. The infinite part counts ordinary primes in a buffered interval and extracts prime tuples whose gaps may vary with the input. The two arguments meet at the exact cutoff
\[
 B=90\,953\,418\,231\,753\,380\,142.
\]
The file uses \(n\) for the current number of active labels. Its initial value is the circle size \(2m\). A step must reduce \(n\) while controlling the number \(k\) of prescribed boundary paths.

I reviewed the supplied 420,808-byte, 10,697-line source, SHA-256 `563bd5b208ba1e1a1049d408560148c0f90fe927d6e95e1b5e87584d6ec45b7d`. The line numbers below refer to that source. I independently recomputed its integer certificates. I did not run Lean or inspect an official build log. Construction of the boundary paths and their conversion into a circle are outside this audit. [Source](proof.lean)

## The finite induction

`Small n` gives a prime \(p>n\) with \(\lfloor p/2\rfloor+7\le n\) and with \(p+2,p+6\) also prime. For \(k\ge4\), `Drop n k` gives primes \(p,p+2d,p+2d+2e\), where
\[
 n<p,\qquad \lfloor p/2\rfloor+2k+d\le n,\qquad
 0<d\le e,\quad 2d+e\le k,\quad
 10000(k-d)\le p-n-1+2k.
\]
The last condition is the required bound for the **child**. Lines 2127–2165 show how one interval record proves both statements for every \(n\) in its inclusive range and every eligible \(k\). When its longer gaps do not fit, the same record supplies \((d,e)=(1,2)\), which fits every \(k\ge4\).

The 288 interval records have first range \([40000,44920]\), consecutive lower endpoints one greater than the previous upper endpoint, and final upper endpoint \(B\). For \(57\le n<40000\), twelve more intervals establish `Small n`. The condition \(k\ge4,\ 10000k\le n\) cannot hold below 40000. Every asserted primality in these tables traces to a Lucas certificate, with repeated factors allowed in the complete factorization of \(p-1\). The proof checks the full exponent and the exponents \((p-1)/q\) for each prime factor \(q\), and proves the factors prime using earlier rows. See lines 2198–2214, 7063–7078, 7267–7277 and 7590–7652.

`primeForTwo` at lines 10600–10616 requires \(56<n\le B\) and even \(n\). Its conclusion supplies **two** primes \(p,p+2\) with \(p>n+2\) and \(\lfloor p/2\rfloor+5\le n\). For \(n+2\le B\), apply `Small` to \(n+2\). Otherwise parity forces \(n=B\). Apply `Small B` directly. The candidate \(p=B+1\) is impossible because
\[
 p+2=B+3=5\cdot18\,190\,683\,646\,350\,676\,029>5.
\]
Parity excludes \(p=B+2\). The stronger lower bound ensures that expanding from \(k=2\) leaves at least eight active labels with \(k'=3\). It avoids the excluded seed \((6,3)\).

| Finite case | Supply | Child \((n',k')\) |
|---|---|---|
| \(2\le n\le56\) | \(k\le3,\ 2k\le n,\ (n,k)\ne(6,3)\) | Direct seed |
| \(n>56,\ k=0,1\) | \(p,p+2\) from `Small n` | \((p-n-1+2k+2,\ k+1)\) |
| \(n>56,\ k=2\) | Strengthened pair from `primeForTwo` | \((p-n-1+6,\ 3)\) |
| \(n>56,\ k=3\) | \(p,p+2,p+6\) from `Small n` | \((p-n-1+6,\ 2)\) |
| \(n>56,\ k\ge4\) | \(10000k\le n\) and `Drop n k` | \((p-n-1+2k,\ k-d)\) |

The prime \(p\) is odd, hence \(p-n-1\) is even. The room inequalities give \(n'<n\) in each step. The last row carries \(10000k'\le n'\), so it too avoids \((6,3)\). This establishes closure for the entire hypothesis of `finiteDescent`, which allows either \(k\le3\) or \(10000k\le n\). See lines 2075–2115 and 10620–10651.

## The lower bound for ordinary primes

The actual input to the large step is `Erdos473PackedCount.count` at lines 10578–10588. For **every integer** \(N\ge B\) it proves
\[
 \#\{p\text{ prime}:\lfloor33N/34\rfloor<p\le N\}>
     0.0127\,N/\log N.
\]
It comes from the strict lower bound \(\theta(N)-\theta(\lfloor33N/34\rfloor)>0.0127N\), since each prime contributes at most \(\log N\). The separate estimate for \((n,1.21n]\) at lines 9353–9411 is not the input used at line 10664.

* **Weighted factorials.** With \(M=\lfloor33N/34\rfloor\), the source forms a balanced linear combination of \(\log(\lfloor N/j\rfloor!)\) for \(1\le j\le900\), and subtracts its value at \(M\). Its weights \(b_j=jz_j/10000\) satisfy \(\sum b_j/j=0\), growth \(-\sum(b_j/j)\log j\ge0.99\) and height \(\sum |b_j|\le412\). The main term is at least \(0.99(N-M)\). The two factorial approximations cost at most \(824(2+\log(2N))\). Expanding the factorials against the von Mangoldt function reduces the other error to a weighted count over quotient intervals. See lines 9420–9553 and 9873–9959.
* **Quotient intervals.** For \(m=\lfloor N/p\rfloor\), the correct prime interval is \((\lfloor N/(m+1)\rfloor,\lfloor N/m\rfloor]\). The two possible endpoints for \(\lfloor M/p\rfloor\) are \(u=\lfloor33m/34\rfloor\) and \(v=\lfloor(33(m+1)-1)/34\rfloor\). Indeed \(33m\le\lfloor33N/p\rfloor<33(m+1)\), and these 33 integer possibilities span at most two quotients on division by 34. An extra unit at quotient zero accounts for \(M<p\). The upper-bound sieve, specialized to modulus one, bounds prime mass in each shell. The 125,000 shell estimates together cost at most \(0.0124N\). See lines 8496–8524, 8607–8634, 9563–9663 and 10440–10563.
* **Tail and prime powers.** Set \(t=\lfloor N/125001\rfloor\). For \(N\ge B\), one has \(t\ge10^{14}\) and hence \(\psi(t)\le1.1081t\). Also \(\psi(N)-\theta(N)\le2\cdot10^{-9}N\). The residual costs at most \(412\big(\psi(t)+\psi(N)-\theta(N)\big)\), in addition to the shell costs. Conversion of the resulting lower bound on \(\psi(N)-\psi(M)\) to one on the theta difference costs at most one further \(\psi(N)-\theta(N)\). See lines 9324–9350 and 9675–9740. As a separate check on the margin, \(824(2+\log(2N))/N<10^{-6}\) throughout this range by \(\log(2N)\le\sqrt N\) for \(N\ge16\) and \(\sqrt N\ge9\cdot10^9\). The lower bound after these errors, divided by \(N\), exceeds
  \[
  0.99/34-0.0124-412(1.1081)/125001-413(2\cdot10^{-9})-10^{-6}
    >0.01306>0.0127.
  \]

## From many primes to the two descent operations

Put \(H=\log(2n)\), \(C=10^6\). The uniform bounds \(H\ge45\) and \(10^{12}H^4\le n\) hold for \(n\ge B\). Apply the prime count at **\(N=2n\)**. The full interval has more than \(0.0254n/H\) primes. Deleting the rightmost \(R=8\lceil CH^3\rceil+8\) integers leaves more than \(0.02538n/H\) primes in
\[
  (\lfloor33(2n)/34\rfloor,\ 2n-R].
\]
The removed portion leaves room for the subsequent moves. Partitioning into intervals of width \(W=\lfloor1.31CH^3\rfloor\) gives one set of diameter strictly less than \(W\) containing more than \(0.56CH^2\) primes. See lines 7785–7795, 7881–7896, 8797–8875.

1. Narrower boxes of width \(\lceil9H\rceil\) give a pair \(p<q\) in that set with \(q-p\le10H\).
2. For the triple, let \(D=\lceil0.368CH^2\rceil\) and fix the greatest prime in the set as a center. If there were no \(p<q<r\) with \(D\le q-p\le r-q\), the inner ball and each successive dyadic annulus would have diameter less than \(D\). Each such cell contains at most \(D/\log z+z^2\) primes by the same interval sieve, where \(z=(16H)^{0.97}\). The source chooses \(j=\lceil\log(3.6H)/\log 2\rceil\). Then \(W<2^jD\) and \((j+1)(D/\log z+z^2)<0.558CH^2\), contradicting the density. The resulting triple has \(0.368CH^2\le q-p\le r-q\) and \(r-p<W\). Each extraction uses primes from the same buffered interval. The two extracted tuples need not share their first prime. See lines 7815–7878, 8662–8720 and 8757–8779, 8878–8943.

For either move, put \(u=p-n-1\) and \(t=(2n+1-p)/2\). Oddness gives \(n=u+2t\). The lower endpoint gives \(16n\le17u+17\) and the upper endpoint gives \(u+R\le n\). These control the child's logarithmic budget and its strict decrease, respectively.

| Large case | Boundary update | Reason the update fits |
|---|---|---|
| \(k\le0.99CH^3\) | \(d=(q-p)/2\). Child \((u+2k+2d,k+d)\). | \(0<d\le5H\), within the parent's slack. |
| \(0.99CH^3<k\le CH^3\) | \(d=(q-p)/2,\ e=(r-q)/2\). Child \((u+2k,k-d)\). | \(d\ge0.184CH^2\), \(d\le e\), and \(2d+e\le3(r-p)/4<0.9825CH^3<k\). |

In both cases \(2\le n'<n\), \(k'\le C(H^3-0.183H^2)\le C\log^3(2n')\), and \(10000k'\le n'\). Parity holds because \(n'\equiv u\equiv n\pmod 2\). Lines 8955–8999 and 9020–9096 establish this full step. Lines 10655–10683 send every \(n\le B\) to the finite induction and use the decreasing large step for every \(n>B\). Both branches preserve the hypotheses needed by the next. In particular \(B\) is covered directly and \(B+2\) is an admissible large even input. The starting boundary has \(k=0\). No fixed-gap prime assertion for infinitely many inputs is required.

## Independent arithmetic replay

All computations here used Python integers read directly from the supplied source. For the prime table I checked the division into 74 blocks, all 4,722 distinct entries, every predecessor index, every full factor product and modular exponent condition. The maximum prime was 164,871,446,575,239,817,487. I then resolved each group reference against these verified rows and checked both gap identities and all eight `Feasible` inequalities. All 288 records and all twelve small ranges passed. At the last record the actual first prime is 164,862,025,888,046,214,797, independently confirming ample space above \(B+2\).

For the factorial certificate I decoded the 900 signed 15-bit entries. I found \(\sum z_j=0\), \(\sum|jz_j|=4{,}114{,}844\), and verified the integer inequality \(27^{10000}\prod_j j^{\max(z_j,0)}\le10^{10000}\prod_j j^{\max(-z_j,0)}\) underlying the growth bound. I computed \(F(m)=\sum_j jz_j\lfloor m/j\rfloor\) by adding \(jz_j\) at each multiple of \(j\) and taking cumulative sums. This bypasses the source's packing and unpacking of the floor table. For each \(1\le m\le125000\) I used the source's \(u,v\) above and its twelve sieve constants, with
\[
 E(i)=F(i)+10000\,\mathbf1_{i=0},\quad
 h_m=\max(0,F(m)-\min(E(u),E(v))),\quad
 c_m=1+\left\lfloor\frac{10^8 h_m\,\mathrm{deci}(m)}{10m(m+1)}\right\rfloor.
\]
All 25 published checkpoints matched. The final sum was **12,368,280,909**, below the budget **12,400,000,000**. The denominator in the transfer to the real weight is \(10^{12}\). These recomputations check the principal finite data behind the mathematical argument. They do not measure elaboration or certify a Lean build.
