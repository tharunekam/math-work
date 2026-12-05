# Even-distance boundary sensitivity

Use moving-left rows obeying B(t+1,j+2)=B(t,j) XOR (B(t,j+1) OR B(t,j+2)). Start two histories x,y with the same bit at 0 and opposite bits at 1. Assume their other initial sites through 2m agree, and allow arbitrary subsequent inputs at 0 and 1. Write δ for their XOR. At time s the discrepancy at 2s+1 equals one, while all positions strictly beyond it through the observed boundary still agree.

For 0≤s<m the recurrence therefore gives

    δ(s+1,2s+2) = δ(s,2s) XOR ¬x(s,2s+2).

At the updated cell the OR terms see complementary first inputs and a common second input c. Their difference is one exactly when c is white. Induction from δ(0,0)=0 gives

    δ(m,2m) = XOR of ¬x(s,2s+2) for 0≤s<m.

Each observed x-bit agrees across the two histories and is independent of the discrepant low bit. It lies on the fastest ray from initial site 2. An even right boundary can thus lose the signal by parity cancellation. At odd distance 2m+1 the corresponding maximal-speed signal is always one.

This cancellation permits genuinely different infinite inputs to the same controlled strip. At distance eight, start at word 7 and repeat either of these loops. The low bit represents site one.

    7 → 18 → 126 → 7
    7 → 19 → 123 → 18 → 126 → 7

Both white boundaries persist at every tick of both loops. The first successor's low bit is zero on one loop and one on the other. The example concerns the controlled strip before imposing the doubled-clock complementary-shift constraint or the singleton seed. In fact the complement-pair calculation at width eight has no recurrent component. The Lean declarations `even_boundary_parity` and `width_eight_fork` in `Rule30WestClockPivots.lean` express the exact parity formula and each literal edge of the two cycles, respectively.
