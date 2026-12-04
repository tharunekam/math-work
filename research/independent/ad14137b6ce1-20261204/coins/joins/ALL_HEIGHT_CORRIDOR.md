# An all-height corridor with room below one binary block

Let B be the last initial dyadic coin and A the first non-dyadic coin. In the archived rank-ray reduction, Q is a dividing dyadic step and s=log₂(B/Q). Under uniqueness of all optimal multisets and unbounded successor gaps, a full ray of rank h at start N≥B with s≥3h+1 is impossible whenever

2A−N > (0.987)B.

The same argument permits the sharper exact fraction in corridor-stitch-H80.json. The terminal dimensions needed by the one-sided first-offset bridge are already covered at ranks one and two and at (h,s)=(3,7),(4,8),(5,15),(6,19), using their own rooms below B. In particular rank four at dimension eight has room 1307089/1310720, and is independent of the 0.987 bound at dimensions s≥3h+1.

## Explicit heights through 79

The archived height-three through height-six gates, the receipts for heights seven through nine, and the replay of the 457 gates at heights ten through fifteen give the initial tables. Heights 16 through 79 add 18,638 exact gates. Each chooses a fingerprint, the zero-exception signed center bridge, or the separated-side signed-word bound combined with an integer bin dual. The program verify_middle_startup.py recomputes every full room from its compact choices, the lower rows, and the selected integer-count or charged-pressure source. The choice file incorporates hashes for each selected count source. The maximum room needed at s≥3h+1 through 79 is Γ₉(28)=8520460270559/8796093022208, approximately 0.9686641841.

## The finite and infinite higher heights

The 309,876 gates at heights 80 through 327 have already been independently replayed. Their total allowance is less than 0.043758577B. A path exits this slab to lower height q only by fractional refinement, a separated prefix, or a zero-exception bridge prefix. The entered dimension is respectively at least

- 2·80+q+2, since the source s≥3h+1 and s′−q≥s−h+1;
- 80+2q, since s−l≥h+2 and the qth separated prefix has dimension at least s−l+2q−2;
- 14+T(q), since the least recorded window loss is c=12, the bridge has l≤s−c−2, and its guarded local dimension is at least T(q).

Here T is the signed bridge's dimension threshold, recorded in FINITE_PRESSURE_SLAB.md. Every one of these entrance dimensions is at least 3q+1. A lower room at a smaller legitimate dimension applies at any larger dimension by taking a dyadic subray at the same starting point.

For q≤15 the checker takes the already proven exact room at the minimum of these dimensions. For 16≤q≤79 the weaker room at dimension 3q+1 suffices. The resulting maximum is Γ₇₉(238), approximately 0.9238762401. Consequently all finite slab room is below (0.923876241+0.043758577)B, which is strictly below the previously established height-nine maximum. This gives a common room below 0.969B for every height through 327 at s≥3h+1. The sparse-cone outlet has room 3B/64.

The independently audited transient-pressure argument from height 328 onward charges less than 0.017758406B along any remaining higher-height dependency chain. The common all-height bound is therefore less than (0.968664185+0.017758406)B<0.987B. The exact result in the receipt is approximately 0.9864225891499762B.

## Reproduction

Run these commands from this directory after making the frozen archived inputs available.

1. `python verify_sequential_startup.py 15`
2. `python verify_middle_startup.py 79`
3. `python finite_pressure_slab.py 80 327`
4. `python stitch_startup.py 80`

All comparisons and sums relevant to the proof use integers or rational numbers. The full rank-ray argument, the uniqueness-to-ray reductions and the first-offset bridge are separate mathematical components. The numerical assembly is a paper-and-exact-arithmetic result. It does not itself create a Lean root certificate.
