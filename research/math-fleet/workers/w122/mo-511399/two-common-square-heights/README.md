# Two prescribed square heights in the MO 511399 product

For each of the 2,016 choices of integers $1\le u<v\le64$, the search enumerated every $1\le a\le10^{30}$ for which both $1+au$ and $1+av$ are squares. Across all pairs this gave 18,267 distinct coefficients. Taking every three different common coefficients produced 641,326 occurrences, or 360,338 distinct triples after dividing by their common gcd.

For a triple with gcd $g$, both $gu$ and $gv$ are positive inputs for its normalized coefficients. All occurrences of an identical normalized triple were merged, including occurrences for which no new square had been found. Every input from 1 through 8,192 was tested on every triple. The combined marks in this box and at all prescribed seed positions gave the following counts.

| Positive marks found | Primitive triples |
|---:|---:|
| 2 | 360,105 |
| 3 | 223 |
| 4 | 10 |

A separate squarefree-class and Pell search enumerated **every positive input through $10^{300}$** on all 233 triples from the last two rows. All 233 searches ran to completion, checking 256,797 integer norm records. Exactly 220 triples have three positive inputs in this range and 13 have four. For example, the inputs of $(1,51,6247450)$ are $50,1848,3248,122498$ in the stated range. The larger window applies to these 233 models.

## Enumeration

If $1+au=r^2$ and $1+av=s^2$, take $U=2uv a+u+v$ and $V=2rs$. Then

$$
 U^2-uv V^2=(v-u)^2.
$$

The code enumerates positive solutions through the corresponding bound on $U$, recovers the candidate $a=(U-u-v)/(2uv)$, and tests both squares with integer square roots. When $uv$ is a square, the two factors of the difference of squares divide $(v-u)^2$. Otherwise, write $D=uv$, $k=v-u$, and $g=\gcd(U,V)$. Then $g\mid k$. For $U'=U/g$, $V'=V/g$, and $M=(k/g)^2$, one has $\gcd(V',M)=1$. Thus $U'\equiv zV'\pmod M$ for a root $z^2\equiv D\pmod M$, with the class modulo 1 represented by zero. Writing $U'=Mp+zV'$, the difference between $p/V'$ and $(\sqrt D-z)/M$ has absolute value $1/(V'^2(U'/V'+\sqrt D))<1/(2V'^2)$. The reduced fraction is a continued-fraction convergent. Enumerating all CRT roots and convergents through the height ceiling covers every solution.

For the small input scan, a residue filter removes $x$ only when a prime sees a nonzero quadratic nonresidue of the full product. Every surviving candidate is checked by an integer square root. The independent small control brute-forces every coefficient through 7,500 for heights through 12. It compared all 20,992 product evaluations for the resulting 41 occurrences and found the same marks as the sieved routine.

For the large input scan, the squarefree part $d$ of $1+cx$ divides the squarefree support of $(a-c)(b-c)$. Indeed, a prime occurring to odd order in the last factor must divide another factor to odd order and cannot divide $x$. Coprimality, residue, and local square filters restrict this finite set. For each retained class, $U=2abx+a+b$ satisfies $U^2-abdV^2=(b-a)^2$ with $V=2\sqrt{(1+ax)(1+bx)/d}$. The search repeats the exact norm procedure and then checks the third factor and the full product. The rows in `projected.jsonl.gz` carry every recovered pair $(x,y)$, all bounds, and the actual per-model counts.

## Chords and translations by points of order two

The group law gives a second search beyond the 8,192-input window. On each occurrence, let $S,P,Q$ be the positive-ordinate points at inputs $0,gu,gv$. Starting from their three abscissas, the program formed all tangent abscissas and all chord abscissas between distinct seed points with both relative signs. It tested these 7,695,912 rational abscissas and each of their three translations by a nonidentity rational point of order two. If $A=abc$, translation by the point at $-1/i$ sends $x$ to

$$
 -\frac1i+\frac{(i-j)(i-k)}{A(ix+1)},\quad\{i,j,k\}=\{a,b,c\}.
$$

The test used exact rational division and retained positive integral inputs above 8,192 distinct from the two seeds of that occurrence. A direct product-square check verified every result. Exactly 1,576 distinct primitive triples gained such a mark. Merging with the earlier Pell results gives 1,806 triples, of which 1,793 have three known marks and 13 have four. The chord calculation searches a specified set of group elements irrespective of the size of their inputs.

Each pair of seed points also has the same three square classes in the monic model with coordinate $X=Ax$. For $R=P\pm Q$, the chord line at $-A/i$ gives a signed square root $r_i$ of $X(R)+A/i$ after division by the rational square root of $(X(P)+A/i)(X(Q)+A/i)$. The classical halving formula has the four abscissas $X(R)+r_1r_2+r_2r_3+r_3r_1$ from independent sign choices modulo simultaneous sign reversal. The computation checked all 15,391,824 abscissas. A separate rational implementation verified the ordinate is a rational square and duplication recovers the prescribed signed chord on all 984 small-control cases. The 811 models with an extra integral abscissa above 8,192 in this test had already occurred in the chord search.

Every extra integer from either group search equalled $(c-a-b)/(ab)$. At that number $1+cx=(1+ax)(1+bx)$. A second complete Pell projection covered the 398 additional marked models whose largest coefficient is at most $10^{12}$. All 321,598 norm records were tested. Each of those 398 models has exactly three positive inputs through $10^{300}$. Together the two projections cover 631 distinct primitive models through that limit.

## Reproduction

Run from this directory with Python 3 and SymPy.

```sh
python control.py
python paired.py 64 1000000000000000000000000000000 heights64.jsonl.gz
python search.py heights64.jsonl.gz 8192 marks8192.jsonl.gz
python merge.py heights64.jsonl.gz marks8192.jsonl.gz all-rich.jsonl
python compressed_projection.py all-rich.jsonl projected.jsonl.gz 300 250000
python chords.py heights64.jsonl.gz chords.jsonl.gz
python check_halves.py
python halves.py heights64.jsonl.gz halves.jsonl.gz
python enrich.py projected.jsonl.gz chords.jsonl.gz
python compressed_projection.py chord-projection-input.jsonl chord-projected.jsonl.gz 300 250000
python receipt.py
```

The output order can vary between the two supplied enumerations of the 233 rich models. The per-triple rows and the verified integer witnesses identify the results independently of order.
