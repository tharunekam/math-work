# Raising the 65/64 cubic price to 9/8

Keep the 65/64 rank progression, offsets $0,\ldots,160$, exponent budget 664, and the four physical shifts in UnitGeometricScalar. Set the number of diagonal bins to $J=68086$. The original kernel proofs of the admissible shifts and the exponent bounds apply unchanged.

For $s_d=4,3,2,1$ according as $d<2$, $d<5$, $d<9$, or $d\ge9$, put

$$E_d=(1+\mathbf{1}_{d>0})
 (64^{4d+6s_d}65^{664-4d-6s_d}+64^{2d+6s_d}65^{664-2d-6s_d}),\qquad
 Z_J=\sum_{d=0}^{160}(J-d-s_d)_+ E_d.$$

The scalar governs the ratio of allowed cubic prices through
$$L_J=(65^4-64^4)^4Z_J^2,\quad
 U_J=65^{1328}(8J(65^4-64^4)+16\cdot65^4)
 (J(65^{12}-64^{12})+2\cdot65^{12}).$$

Exact integer arithmetic gives $8L_{68086}>9U_{68086}$, whereas $8L_{68085}\le9U_{68085}$. Their ratios are approximately 1.12500002129398 and 1.12499999647481. The normalized signal $Z_J/J$ increases with $J>0$ because each summand's factor is $(1-(d+s_d)/J)_+$. The two normalized upper factors decrease. Thus 68086 is the smallest integer bin count in this fixed family reaching strict price 9/8. The geometry uses endpoints $64^{272344}$ and $65^{272344}$.

Every injective natural-valued integer $B_3$ enumeration has arbitrarily late ranks $i$ with $a_i>(9/8)i^3$ in positive-rank notation. For increasing enumerations, a prefix ending at $n=i+\lfloor i/25\rfloor$ has a contiguous terminal interval of unit-cubic violations taking up at least $1/26$ of all ranks, because $9\cdot25^3-8\cdot26^3=17$. The scalar source and geometric adapter are included for pinned Lean verification. The threshold is a finite constant in the original Erdős problem.
