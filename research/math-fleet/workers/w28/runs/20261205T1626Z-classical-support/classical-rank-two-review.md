# Independent review of the classical two-base classification

For positive n satisfying 2φ(n)=n+1 and ω(n+1)≤2 the six values are 1, 3, 15, 255, 65535 and 4294967295, conditional only on the project's existing exhaustive theorem for 4φ(m)=3m+1 with ω(3m+1)≤2. The independent part below eliminates every n>1 prime to 3. All six witnesses have n+1 a power of two.

The equation forces n odd and gcd(n,φ(n))=1, so n is squarefree. Write n+1 as a power of two times a possible power of an odd prime q. For each p|n we have p−1|φ(n), so p=1+2^a q^b with a≥1. If 3∤n, the eligible pure factors (b=0) are Fermat primes 1+2^(2^j), j≥1. The product of their Euler factors, even when enlarged to all Fermat numbers through index K, is (3/4)/(1−2^(−2^(K+1))). A subset has product at least 3/4. This alone suffices when the successor is a power of two and n≥75.

For b≥1 the sum of reciprocals of eligible primes is bounded above by Σ_(a,b≥1) 2^(−a)q^(−b)=1/(q−1). Each finite Euler product is at least one minus that sum. For q≥5 the whole ratio is at least (3/4)(1−1/4)=9/16.

For q=3, take the rectangle 1≤a≤4 and 1≤b≤3. Trial division finds the primes 7, 13, 19, 37, 73, 109 and 433 in it. Bounding the two outer strips, including their overlap twice, gives reciprocal tail at most (2^(−4)+3^(−3))/2 = 43/864. Multiplication of the seven Euler factors, the pure lower bound and 1−43/864 gives exactly 111696143616/220411358713. It exceeds 38/75 because 75·111696143616−38·220411358713=1579140106>0. For n≥75 the equation requires φ(n)/n≤38/75. For 1≤n<75 coprime to 3, counting units directly gives only n=1.

For 3|n write n=3m. Squarefreeness gives 3∤m. Multiplicativity gives 2φ(n)=4φ(m) and n+1=3m+1. The five values from the existing classified branch are m=1, 5, 85, 21845 and 1431655765. The script checks the five images and n=1 independently by trial division. Their exhaustiveness on the 3|n branch uses the existing support theorem and is not reproved by this small script.

The count here is on n+1. Lehmer, Wong, and Bhattacharjee studied bounds on the number of primes in n; Bhattacharjee's Theorem 1.4 gives the known list through ω(n)=8. The six numerical witnesses are classical. This review establishes no claim of priority for the support argument. [Preprint](https://hexagonmath.org/pdf/2610.00454v2)
