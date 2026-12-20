# A width that is always white at every multiple of the lag

For r≥0 let B(r) count the members below r of the sequence 0,1,3,11,2059,… with next term s+2^s. In the two-track evolution of this package, at every multiple of 2^r the first track is white in its first

**1+r−⌊B(r)/2⌋ sites**

for every possible anchored initial second track. In particular this holds for all three observations at any odd multiple of 2^r. An obstruction that rejects even one input needs at least one more site. The universal lower width is r−O(log* r).

Write N_k(t)=binom(t,k) modulo two. Lucas's bitwise identity gives N_jN_k=N_(j OR k). Exclusive summation sends N_k to N_(k+1); time shift by one sends N_k to N_k+N_(k−1) for positive k and preserves N_0. Let D_0=0,D_1=1 and D_(n+1)=1+max{a OR b : 0≤a≤D_n, 0≤b≤D_(n−1)}. Starting with B_0=1,A_0=0, the largest Newton index in A_i is at most D_(2i−1) for i≥1, and that in B_i is at most D_(2i). For A_i integrate A_(i−1) OR B_(i−1). For B_i integrate the time-shifted A_i OR B_(i−1), then add the initial B_i bit as a constant. The time shift increases neither degree nor the spatial envelope. The identity u OR v=u+v+uv in the field of two elements gives the stated induction.

The first index with D_j=2^r is j=1+2r−B(r). The envelope calculation starts at D_1=1. On reaching D_j=H=2^r with predecessor H−d, the next value is 2H−d+1. It equals 2H exactly when d=1; the next deficit is then H. Otherwise the subsequent value is 2H because H OR (H−1)=2H−1, and its deficit is d−1. Thus the exponent advances after one step at the listed exceptional exponents and after two at every other exponent. [Full predecessor calculation and source attribution](https://github.com/tharunekam/math-work/blob/60973dcc26935f9193dc27b382beba77bdf23b43/research/math-fleet/workers/w383/temporal-dyadic/edges/NEWTON-ENVELOPE.md)

If 0≤i≤⌊j/2⌋ then A_i has period dividing 2^r, since all its Newton indices are below 2^r. It equals its initial zero at the claimed multiples. The number of these sites is 1+⌊j/2⌋=1+r−⌊B(r)/2⌋. The associated B degrees are at most D_j, so the complete pair has period dividing 2^(r+1) on the same sites.

The accompanying program evolves every anchored initial word through the whole doubled period at ranks 0 through 12. It checks agreement of A at every corresponding tick, and exact return of the complete pair. The proof applies to all ranks.
