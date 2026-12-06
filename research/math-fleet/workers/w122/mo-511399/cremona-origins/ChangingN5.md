# All positive inputs on the fifth varying-parameter curve

For \((a,b,c)=(1,299,293765200158379)\), the product \((1+x)(1+bx)(1+cx)\) is a square on exactly four positive integers.

| Input \(x\) | Positive square root |
|---:|---:|
| 195 | 809,099,884,516 |
| 255 | 1,209,201,783,136 |
| 893 | 7,913,284,856,064 |
| 982,492,308,221 | 288,622,049,578,609,858,483,733,760 |

The [varying family](../b18-unit/ChangingFamily.md) gives the four inputs. The [first forty specializations](ChangingFirstForty.md) cover them through \(10^{1500}\). The following certificate covers all heights for this specialization.

Write \(1+a_ix=d_i y_i^2\) with squarefree positive \(d_i\). Enumerating primes in the three coefficient differences and testing the original local moduli gives 56 classes. Testing the square equations also modulo 353 and 3527, both divisors of \(c\), leaves 14. On the four classes with \(d_1=(c-1)/b\), use \(U=bcx+(b+c)/2,\ D=bc d_1=c(c-1),\ K=(c-b)/2\). On the others use \(U=299x+150,\ D=299d_3,\ K=149\). In both cases \(U^2-DV^2=K^2\).

One of the fourteen classes would give an integral norm-one unit with signs \((-,-,+)\) at the primes 13, 23, and 5. A relation among seventeen convergents gives a norm-one unit with signs \((+,-,+)\). The cyclic group of positive norm-one units, together with simultaneous negation, rules out the candidate. [Proof of the unit obstruction](RamifiedUnitSieve.md)

The remaining thirteen classes have 25 generalized Pell sequences. For two of them the [continued-fraction method](ChangingN4.md) walks positive-unit periods of 2,672,970 and 111,607,086. Each has one sequence, eliminated modulo 79 and 179 respectively. The usual balanced generalized Pell enumeration handles the other eleven.

For the integral short model take \(P=bc,\ S=b+c+bc,\ X=9Px+3S,\ Y=27Py\). The coefficients are
\[
 A=-207614071474337312533066194432786348,\qquad
 B=36409678274532280411830718888950801740290304038129872 .
\]
Then \(0<-4A^3-27B^2<3\cdot10^{102}\). The constants in [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2) satisfy \(c_1<10^{61},\ c_2<10^{77}\). Their bound on \(\log\max(|X|,|Y|)\) is less than \(10^{192}\). In both transforms \(U+V\sqrt D\le2U<X\), and the positive unit is larger than \(e\). Every nonnegative Pell index is therefore below \(10^{192}\).

At index modulus 720720 the base tests eliminate 17 of the 25 sequences. On each of the remaining eight, 90 lifts preserve only the signed representatives \(0,\pm1\) that were initially admissible. The 5,308 prime tests give a 199-digit index modulus. Direct substitution of every allowed nonnegative representative yields the four rows above and \(x=0,y=1\).

~~~sh
node complete-changing-n5.mjs
~~~

[Certificate](changing-n5-certificate.json) · [Shared verification](changing-fiber-verify.mjs) · [Fourth specialization](ChangingN4.md)
