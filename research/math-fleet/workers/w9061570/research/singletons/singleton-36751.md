# The greatest prime must have at least 36,752 digits for a preceding cofactor through 100 million

The complete terminal-multiplicity search excludes every repeated greatest prime when the preceding cofactor F is at most 100,000,000. In the singleton case, the original equation forces (F−10)q=10C·10^L+1, where q has L digits and C is the preceding factor encoding. All positive integral lengths for these cofactors belong to the 937 recorded progressions.

Enumerating all 937 through 36,751 digits gives 242 integral quotients. Of those, 219 have an explicitly verified proper prime divisor and 23 have a complete base-two Fermat residue different from one. This includes all 131 quotients through 20,000 digits, including the six consecutive-window cases from previously permanent covering families. Each small divisor was checked both for primality and against the exact numerator modulo (F−10) times the divisor. The receipts archive the full Fermat residues; the Python replay reconstructs each entire positive quotient and recomputes all 23 modular powers.

Thus every putative fixed point with preceding cofactor in the stated range has a greatest prime of at least 36,752 decimal digits. Larger cofactors and longer singleton candidates remain available.
