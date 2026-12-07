# Exhaustive maximum-height shells

A signed square-pyramidal witness gives three odd coordinates x_i=2a_i+1 with sum F(x_i)=N, where F(t)=t³−t and N=24n. Here n≥0. The shell bounds the largest of the three absolute odd coordinates, inclusive. The production target n=8782 has no odd root of F(t)=210768; this rules out a pair of exactly opposite coordinates. The program checks this condition for every target in height mode.

Let X≤Y≤Z be the sorted absolute odd coordinates, with A≤Z≤B. The CLI verifies 6(A−1)²>N and A³>10^6 N. The largest and second largest must have opposite signs because F(Z)>N and F(Y)≥F(X). For Z>Y, the odd integers differ by at least two, and F(Z)−F(Y)≥F(Z)−F(Z−2)=6(Z−1)²>N. Therefore the smallest has the sign of the second largest. Write epsilon for the sign of the largest. Then F(X)=F(Z)−F(Y)−epsilon*N.

Set s=(Z−Y)/2, r=(Z+Y)/2=Z−s, j=epsilon*s and z=−epsilon*X. These are precisely the pair-coordinate variables used in the raw rectangle search. Both signs are tested. All necessary search bounds follow by integer arithmetic:

1. One must have Y>7937 Z/10000. Otherwise F(Z)−2F(Y) is greater than Z³/10^6>N, since 10000³−2·7937³=1988094>10^6, and F is increasing for positive t≥1. This contradicts F(Z)−2F(Y)≤N. Thus every admissible s is at most floor(2063 B/20000).
2. Since A−s≤r≤B−s and r≥0, the range of F(X) follows from F(X)=2s(s²−1)+6sr²−epsilon*N. Also X≤Y≤B−2s. The program takes inverse cubic bounds using a floating-point estimate followed by exact integer adjustments certifying both neighboring inequalities.
3. When s³>4N+8s, one has X>769s/100. For t=X/s≤7.69, t³−6(t+1)²−2≤−1/4 (the only critical point in this interval is a minimum; check both rational endpoints). But r≥s+X requires s³[t³−6(t+1)²−2]≥X−2s−epsilon*N≥−2s−N. This is impossible under the stated threshold.

For each s, enumerate every root of z³−z−N modulo s by factoring s, finding the roots modulo its prime powers, and applying CRT. Only values of the appropriate signs and parity in the certified bounds on X can contribute. A true solution must pass all quadratic-residue filters and the exact integer discriminant check. The final code checks X≤r−s and A≤s+r≤B, reconstructs (a,b,c), and evaluates the original three pyramidal numbers separately with GMP.

## Build and usage

    g++ -O3 -std=c++17 -Wall -Wextra band.cpp -lgmpxx -lgmp -o band
    ./band --height n minHeight maxHeight
    ./band --height n minHeight maxHeight lowJ highJ

Here the first numerical CLI argument is n (8782 for the active target). The two optional j endpoints split the interval 1 through floor(2063·maxHeight/20000) into inclusive, nonoverlapping pieces. The former direct rectangular syntax remains available. Each result line records both ranges and all candidate counts.

## Controls

At small heights, independent smallest-coordinate enumeration for n=3,8,9 from 1200 through 3000 gives the exact tuples collected in height-controls.json. The two previously kernel-verified large solutions have canonical pairs inside the following narrow subranges.

    ./band --height 13527 14475142191 14475142195 1318701968 1318702168
    ./band --height 7872 18701473391 18701473395 137541778 137541978

The original Lean witnesses are in the canonical A000330 reductions credited to @retiredrats, in reductions/oeis-a000330.R3.H1.R2.H3.R1.lean and reductions/oeis-a000330.R3.H1.R3.lean respectively.
