# Completing two fixed inputs above the 24,000 coefficient cutoff

Fix two coefficients a<b and two inputs r<s. Write k and l for the squarefree kernels of (ar+1)(br+1) and (as+1)(bs+1). The two products are squares precisely when rc+1=ku² and sc+1=lv². Clearing c gives A u²-B v²=s-r, with A=sk and B=rl. Thus U=Au satisfies U²-Dv²=N, where D=AB and N=A(s-r)>0.

For nonsquare D, write g=gcd(U,v), m=N/g², and q=v/g. Then gcd(q,m)=1 and z=(U/g)/q mod m is a root of D modulo m. For m=1 use z=0. Put p=(U/g-zq)/m. The reduced fraction p/q satisfies

    |p/q - (sqrt(D)-z)/m| = 1/[q(U/g + sqrt(D)q)] < 1/(2q²).

Here U/g>sqrt(D)q, and D≥2. Legendre's criterion makes p/q a regular continued-fraction convergent. All g with g² dividing N, all modular roots, and all convergents through the specified q bound are enumerated. If D is square the two positive factors of N give the solutions directly. Each resulting c is verified by recovering both square roots. A direct reference implementation checks the complete c interval in the small test. The production domain is disjoint from the c≤24,000 census.

For reproduction, run the commands below in this directory. The projection imports the two pinned Python files in the adjacent signature/prerequisites directory. The C++ sweep uses 64-bit linear factors and 128-bit products only within its explicit bounds.

```sh
python3 inverse.py 6 17 8 1 3500 audit-box.json --audit
python3 inverse.py 9 60 12 24001 1000000000000 inverse-12.json
c++ -O3 -std=c++17 -o scan_large scan_large.cpp
python3 large_inputs.py
```

Every qualifying c through one trillion is included for 2≤a≤9, a<b≤60 and at least two inputs through 12. The direct small-coefficient audit independently reproduces 87 triples; the larger region gives 2,644. Each of those larger triples was tested at every positive integer through one million.

All 2,644 Pell extensions completed through 10^60. They give 15 triples with four inputs, 835 with three and 1,794 with two. There are 272 additional marked inputs above one million and 6,153 marked inputs in total. Every reported mark was checked with an integer square root. The full compressed ledgers and their hashes accompany summary.json.

As a check on the coefficient enumeration, crosscheck.py compares every anchor pair for these a,b against the independent triangle method on the full shared region c≤24,000. Run it after generating or decompressing the signature TSV. summarize.py regenerates the compressed tables and aggregate receipt from the inverse and Pell outputs.
