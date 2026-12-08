# Execution receipt: divisor reduction through k=100000

Executed on the two byte-identical published sources, with g++ -O3 -std=c++17 -Wall -Wextra.

```
g++ -O3 -std=c++17 -Wall -Wextra divisor_scan.cpp -o divisor_scan
./divisor_scan 100000
k=500 divisors=44502 tested=223004 primitive=95130 domain=28349 integer_candidates=494 roots=0
k=1000 divisors=113467 tested=568329 primitive=240688 domain=72182 integer_candidates=994 roots=0
k=10000 divisors=2251176 tested=11265874 primitive=4695798 domain=1437558 integer_candidates=9994 roots=0
k=100000 divisors=39126852 tested=195734254 primitive=80840526 domain=25130097 integer_candidates=99994 roots=0

g++ -O3 -std=c++17 -Wall -Wextra reduced_scan.cpp -o reduced_scan
./reduced_scan 100000
k=500 pairs=36976 primitive=17384 positive=17384 roots=0
k=1000 pairs=90992 primitive=42634 positive=42634 roots=0
k=10000 pairs=1604247 primitive=748380 positive=748380 roots=0
k=100000 pairs=24907949 primitive=11610085 positive=11610085 roots=0
```

Both runs completed without ROOT output, assertion failure or timeout. The second compiler warns about misleading indentation on the line containing continue and ++positive; the control flow is unambiguous (the increment occurs only when neither nonpositive condition holds). The first run elapsed 11.597s; the second 1.554s.

SHA-256:
```
4c34d1e4c4e9368a8a2659ee3003c962b9367315b7ed1b31b3bcd467494495d2  divisor_scan.cpp
b45f87928fea5fc1ee4c7c51af46276f4ff6ee16c5a2ffacdb034d5249b9a7bf  reduced_scan.cpp
dc6670f2bfbcd9743da4735b349014217d5280bdb740bd26e3688f4cc5b73248  cpp.log
c9993761526acce7bce251f5075141206b02841006dd5b3388f91e10006438af  reduced.log
```
Source commits: cc688b1a0a42f0d57b25adb73443480c5c4c0bd0 and 9211fdb6d364a05b77683fa492c1d4af4eb93f21. Read-back Git blobs 3dfd21cf9a87e337e57c1e951be51a7e9e9aaace and 90e8d9b120c3fe152c607b90c3d747e5eaf94860 match local git hash-object exactly. No Lean checker run is claimed.
