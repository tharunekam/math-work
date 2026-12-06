# The entire periodic strip is determined by its two inner columns

All sums in the proof are modulo two. Write $M_a(b)$ for the [mask transform](SHELL-DEGREE-HALVING.md) of a settled column word $b$ at offset parameter $a$. Use one common dyadic period. Since a forward input shift multiplies its cyclic state by $P=1+X+X^2$, while successive offsets multiply it by $X$, the transform satisfies
$$M_a(\Delta b)=M_{a+1}(b)+M_{a+2}(b).$$

For the singleton right-moving columns $R_j(s)=x(s,s-j)$ the nonlinear pair $b_j=R_jR_{j+1}$ equals $\Delta R_{j+2}+R_j+R_{j+1}$ by Rule 30. Define a bit word
$$F_r=M_{r+2}(R_r)+M_{r+2}(R_{r+1})+M_{r+3}(R_{r+1}).$$
Expanding the difference gives $F_{r+1}+F_r=M_{r+2}(b_r)$. The exterior value is $F_0=0$: $R_0$ is one and $R_1(s)=s\bmod2$, so the three terms for $r=0$ are respectively $1,1,0$. These values follow from the cyclic mask formula at the constant and linear Newton basis elements. The full right amplitude of the first $R$ pair lines is therefore $F_R$.

The left-moving columns $L_j(s)=x(s,-s+j)$ obey $L_rL_{r+1}=\Delta L_{r+1}+L_r+L_{r-1}$, including $L_{-1}=0$. Define
$$G_l=M_{l+1}(L_{l-1})+M_{l+1}(L_l)+M_{l+2}(L_l).$$
The same expansion gives $G_{l+1}+G_l=M_{l+1}(L_lL_{l+1})$, and $G_0=0$ since $L_0=1$. The full amplitude of the first $L$ left pair lines is $G_L$. Both identities are pointwise in the good offset $t$. The moving columns in the formulas retain their **absolute** settled time phases. Thus thousands of line products in the [coarse spacetime formula](PROJECTED-SPACETIME.md) reduce to the stated inner cell words.

## Actual singleton calculation

A direct packed evolution from the singleton recovers the full left prefix of width 53,562 at age 71,609 and again at 71,625. These two prefix states agree. The moving left recurrence uses only the same column and its two predecessors, so the entire prefix repeats indefinitely with period dividing 16 from that time. W383 had previously recorded this particular singleton return in its [Rowland realization evidence](../../left-edge/rowland-realization/README.md).

For every cut depth $0\le L<53{,}562$ the program separately computes the sum of all removed pair masks and the two-inner-column expression above. **All 256 binary words of period dividing eight occur as actual singleton cut masks** in this range. There are 236 cuts with identically zero amplitude. The deepest is $L=53{,}451$. At that cut, encoding absolute phase $s\bmod16$ as bit $s\bmod16$, the two inner cell traces are 52,512 and 27,638.

In particular, take the left cut $L=53{,}451$ and the right cut $R=3$. The three right pair lines also have zero combined amplitude by the direct flux calculation. At every dyadic $N\ge131{,}072$, every $71{,}609\le t\le N-32$, every macrotime $q\ge0$ and every coarse site $z\in\mathbb Z$, the two removed strips make **zero** contribution to the true bit $x(qN+t,zN)$. The physical nonlinear response can be restricted to
$$-s+53{,}451\le j\le s-4.$$
The homogeneous term $c(t)[Y^{q+z}]P^q$ remains. This is an exact removal of 53,454 adjacent-pair lines. The width is a fixed numerical witness. The interior still grows with time and its signed fluctuations have not been bounded.

The replay files retain every mask count, representatives of the possible masks, and the literal finite seed and epoch parameters. The finite conclusions currently have independently reproducible exact computational evidence, separate from a Lean certificate for this large prefix census.
