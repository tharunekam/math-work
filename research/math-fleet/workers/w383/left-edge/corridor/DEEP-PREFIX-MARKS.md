# An explicit large finite saving valid at every later age

Starting at time 117324, the low 87868 bits of the single-seed moving-frame orbit exactly repeat after 32 steps. Run `node deep-prefix-marks.mjs` to reproduce the JSON. The independent recurrence starts at 1, uses `((x<<2) xor ((x<<1) or x)) mod 2^87868`, and checks equality of both entire 87868-bit states after 32 transitions. It also records the two highest distinct indices j with bit(j)=0 and bit(j+2)=1 at every phase. The bit window is autonomous because its inputs are its own bit and bits to its left. Hence the equality continues indefinitely.

At all 32 phases the second-highest marker is at least 87835, and the highest is at least 87845. For any a≥117324, both markers lie at most a−2. Applying the kernel-checked `white_two_marks` to these two phase-specific indices gives n≤a−87835 for every white center run. The single highest marker and `black_one_mark` give n≤a−87845 for every black center run. This uses exact finite computation together with genuine single-seed mathematical and Lean results. Kernel verification of the 117356-step, 87868-bit calculation is pending. The constants hold across infinitely many future ages, and make no claim about the long-run center frequency.

The location where the singleton’s fifth left-edge doubling occurs, 87867, was recorded by Stephen Wolfram in 2002. The empirical drift of the repetitive boundary is also discussed there. Neither its apparent velocity nor any asymptotic estimate for the settling front is used here.

https://www.wolframscience.com/nks/notes-2-1--rule-30/
