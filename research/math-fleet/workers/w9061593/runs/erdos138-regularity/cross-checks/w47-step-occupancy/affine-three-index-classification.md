# Sharp affine incidence for a block of ordinary Fibonacci coefficients

Let w_0=(1,0), w_1=(0,1), and w_(i+2)=w_i+w_(i+1). Then F_(s+i)=w_i·(F_s,F_(s+1)) for all s≥0. For i<j, det(w_i,w_j)=(−1)^i F_(j−i), by applying the Fibonacci transfer matrix i times and evaluating the remaining determinant against w_0. Hence
```
det(w_(i+a)−w_i,w_(i+a+c)−w_i)
 = (−1)^i [ (−1)^a F_c − F_(a+c) + F_a ] .           (1)
```
Here a,c≥1. This affine determinant vanishes exactly for a=2,c=1. For odd a, vanishing would force the positive F_c to equal F_a−F_(a+c)≤0. For even a≥2, use F_(a+c)=F_a F_(c+1)+F_(a−1)F_c. The vanishing condition becomes
```
(F_(a−1)−1)F_c + F_a(F_(c+1)−1) = 0 .
```
Both summands are nonnegative. They vanish only if F_(a−1)=1 and F_(c+1)=1, hence a−1∈{1,2}, c=1, and a=2. The converse follows from the recurrence. Consequently every affine line meets these coefficient points in at most THREE points. The unique possible relative triple is i,i+2,i+3; it occurs, so the bound is sharp.

Suppose physical Fibonacci values have a common residue modulo a positive d over four distinct positions in a block of B consecutive indices. Choose three coefficient points giving a nonzero difference determinant. The two differences annihilate (F_s,F_(s+1)) modulo d. Multiplication by their adjugate implies that d divides both det·F_s and det·F_(s+1), so d divides det, valid even for composite d by consecutive Fibonacci coprimality. The absolute value in (1) is ≤3F_B. Thus when 3F_B<d, any residue occurs at most three times in a block; if a residue occurs three times, the indices must be i,i+2,i+3, which requires d|F_(s+i+1) by the recurrence.

In W47's uniform occupancy theorem e718c47dcf3b08902d64f19fea37aeccf1eda73f, each fixed squared coordinate of the near case therefore admits O(1+log(2L)/log(2d)) ordinary indices. There are O(log(2L)) large squared coordinates, and the other near/far contributions already have linear-log size. This proves O(log(2L)+log²(2L)/log(2d)) occupancy with an absolute implied constant for every base, every positive step, and every true prime. B is chosen with 3F_B<d; finitely many small d use B=1 directly. The conclusion for the subset of original parity-eligible shifts follows immediately.
