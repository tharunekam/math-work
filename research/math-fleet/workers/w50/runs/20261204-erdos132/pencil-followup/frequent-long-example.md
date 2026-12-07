# Linearly many frequent long lengths at a diameter endpoint

A sublinear bound on the number of frequent long lengths, even restricted to the lengths seen by one diameter endpoint, fails for finite real planar sets. The following family also has linearly many rare lengths. The words frequent and rare use the original unordered-pair cutoff n.

For an integer N≥20 let S_N={i+√2 s : −100N≤i≤100N, −10≤s≤10, i,s integers} and A_N=S_N×S_N. Irrationality of √2 makes each coordinate representation unique. Thus n=441(200N+1)². The opposite corners of the bounding square attain its diameter D, and D/2=100√2 N+20.

For every pair of integers 143N≤x≤144N, N≤y≤2N, take the displacement v=(x+√2,y). Starting at the lower left corner, the endpoint obtained by adding v belongs to A_N. Since √2<1.42 and 142N+20≤143N, this length exceeds half the diameter. Lengths from different (x,y) are distinct: the squared length is (x²+y²+2)+2x√2. Its irrational coefficient determines x and then positivity determines y.

Translation by v realizes exactly (200N+1−x)(200N+1−y)·20·21 ordered pairs. The eight signed coordinate permutations of v are pairwise distinct and give the same count. Choosing one representative of each of the four opposite pairs yields disjoint unordered edges of that length. Its total unordered multiplicity therefore exceeds n, since
```
1680(56N+1)(198N+1) − 441(200N+1)²
 = 987840 N² + 250320 N + 1239 > 0.
```
This gives at least (N+1)² frequent long lengths at the chosen corner and by symmetry at each diameter corner. In particular the pinned count is at least n/[441·201²].

The same family has linearly many rare distances for N≥300. Choose integers x,y between 199.9N and 200N and again use v=(x+√2,y). Each such squared length gives distinct x,y and is realized. Write an arbitrary displacement producing the same length as (i+s√2,j+t√2), where |i|,|j|≤200N and |s|,|t|≤20. Coefficient comparison yields is+jt=x and i²+j²=x²+y²+2−2(s²+t²). In particular (s,t)≠(0,0). For each of the at most 1680 possible (s,t), one line meets one circle in at most two possible (i,j). Thus there are at most 3360 oriented displacement vectors for the chosen length.

Every such vector has |i|,|j|>199N. Indeed the secondary shift in either coordinate has magnitude at most 30≤N/10. If one primary coordinate had magnitude at most 199N, the squared distance would be at most [(199.1)²+(200.1)²]N², strictly less than 2(199.9)²N². Each vector therefore has at most 441(N+1)² ordered realizations. Their total is at most 3360·441(N+1)² < 441(200N+1)²=n, using N+1≤2N. These lengths are all rare, giving at least (N/10)² distinct rare lengths. For N divisible by ten the count is exactly (N/10+1)² in this selected rectangle.

The linear lower bound on the number of frequent long distances is a necessary condition when rare count stays bounded. This construction shows that a universal o(n) upper bound for that pinned frequent count cannot establish the unrestricted problem. It supplies no bounded-rarity example.
