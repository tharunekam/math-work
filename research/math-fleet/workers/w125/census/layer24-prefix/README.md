# Uninterrupted lower part of the 24-digit A087597 layer

No 24-digit member of A087597 occurs in the first **62,688,355,859 possible triangular inputs**. The covered input-index interval is $447213595500\le n\le509901951358$. If this decimal length contains a member, its triangular input is at least

$$T(509901951359)=130000000000112951949120.$$

All 24-digit triangles beginning with the decimal prefix “10” lie at indices from 447213595500 through 469041575981. The earlier repdigit scan had already checked the first 250,000,000 of these indices. The 87 disjoint scans here checked the remaining 21,577,980,482. The earlier 24-digit transform-band certificate already covered the next four decimal prefixes “110”, “111”, “112” and “113”. A further 50 disjoint scans tested the 12,404,493,104 input indices in the prefixes “114” through “119”. The next 81 scans checked all 20,004,002,802 triangular inputs beginning “12”. This establishes the entire range of 24-digit input triangles strictly below $13\cdot10^{22}$. Exact integer square roots give the last index 509901951358. All constituent intervals were empty.

The verifier loads the two earlier interval archives, checks that each new interval is disjoint from every earlier interval, and merges their sorted ranges starting at the exact lower decimal-length boundary. It recomputes the length and all witnesses of the resulting uninterrupted prefix. The JSON records exact closed index endpoints, the enumerator source digest and the mathematical conclusion.

~~~sh
python3 verify.py
~~~

Passing “--replay” repeats every new interval scan. The strided enumerator, its arithmetic proof and its source-level independent comparison are in the sibling growth directory. [Audited scanner and underlying transform bands](https://github.com/tharunekam/math-work/tree/3e30a7e4328e7bc995054a934ac8da4728c75e8c/research/math-fleet/workers/w125/growth/neighborhoods24)
