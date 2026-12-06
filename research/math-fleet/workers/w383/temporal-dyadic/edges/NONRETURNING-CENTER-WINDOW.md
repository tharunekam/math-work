# A nonreturning strip that crosses the true center

At true singleton age 632, take the 16 consecutive phase rows, and take the first 972 pairs from the left. Relative to the left edge of the initial window, the physical center has offset 632, so this finite strip passes through it. Between ages 632 and 648, 218 of the 972 cells entering the wrapped-successor correction changed. The folded correction is nevertheless zero. Each boundary flux is zero and the complete 16-phase Green sum is zero.

The two innermost cell words in **relative** phases $0,\ldots,15$ are 32403 and 63218. The field mask uses offset $h=1-T\bmod16$ in those relative phases. The computation starts with the integer 1 and evolves the full row using the packed single-seed recurrence. It compares the direct sum of the true pair-product words against the two-column flux and the row-difference impulse after every cut. Through all ages $0\le T\le640$ it checked 421,778 cuts, and the eight-bit folded test agreed in all of them. There were 949 zero corrections on windows with at least eight changed entries, and four cases with both zero correction and zero total source.

This is a finite numerical check distinct from the kernel-certified 71,609-step prefix return. Here the rows explicitly differ. It does not assert that the displayed center-crossing cancellation recurs infinitely often.
