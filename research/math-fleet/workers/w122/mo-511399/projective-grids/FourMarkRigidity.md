# All positive replacements retaining three or four marked inputs

For each of the eleven recorded five-input and 84 recorded four-input original curves, fix any two of its positive coefficients. Choose any four of its recorded positive inputs. Among positive replacements of the third coefficient that are distinct from the fixed coefficients, exactly the original third coefficient preserves all four chosen inputs. Both the replacement coefficient and its square class are unrestricted. The complete search with any three retained inputs has exactly seven proper replacement records.

There are $11\binom54\cdot3+84\cdot3=417$ such choices. The exhaustive projection verifies every one. Eight choices also admit a coefficient equal to one of the fixed coefficients. These repetitions yield no admissible original triple.

Let the fixed coefficients be $a,b$, the source coefficient be $c_0$, and three of the chosen inputs be $x_1,x_2,x_3$. Set $s_i=\operatorname{sf}(1+c_0x_i)$. Since $(1+ax_i)(1+bx_i)(1+c_0x_i)$ is a square, a positive replacement $c$ retains $x_i$ exactly when $1+cx_i=s_i u_i^2$ for some integer $u_i$. Equivalently, $s_i$ is the squarefree kernel of $(1+ax_i)(1+bx_i)$, so the same construction applies to arbitrary prescribed heights even without a source coefficient. Thus the three prescribed square classes are known even if their product is nonsquare.

For any pair $(i,j)$ put $H=2x_ix_jc+x_i+x_j$, $k=|x_j-x_i|$, and $d=\operatorname{sf}(x_ix_js_is_j)$. Then $H^2-dV^2=k^2$ for an integral $V$. A split field gives finite divisor enumeration. Otherwise two pair fields are distinct, since equality would make the third pair split. The full generalized-Pell orbit enumeration and Matveev reduction in CompleteThreeFibers.md therefore apply. The arbitrary coordinate order is justified in NineUnrestrictedFibers.md. Each orbit intersection is checked by independent 1024-bit and 1056-bit interval-logarithm computations. At the final candidates the two implementations separately test square and divisibility constraints.

The source checks the original marks, factors the required positive integers using recursively certified prime factors, then selects projections with a split field or two fundamental continued-fraction periods of length at most 3000. This selects 1237 of the 1338 possible three-input prescriptions and proves their complete positive replacement sets using 88,900 orbit pairs. For every one of the 417 four-mark choices at least one of its four three-mark projections is complete. Each surviving coefficient from that projection is tested at all four marks, so the finite period selection leaves no unresolved four-mark case.

The remaining 101 projections are complete by the single-field exponent sieve in SingleOrbitExponentBound.md. It checks 1,871 generalized-Pell orbits, 4,826,124 modular conditions on exponent residues, and a final modulus no larger than lcm(1,…,439). Each remaining projection admits only its source coefficient. All 1,338 three-mark prescriptions are therefore classified. The seven proper three-mark replacement records are below. The pair $a,b$ is fixed.

| Fixed pair | Original $c_0$ | Three retained inputs | Other positive $c$ |
|---|---:|---|---:|
| 1, 28440881 | 8 | 1, 609960, 20720703 | 50555242668840 |
| 1, 97 | 24 | 1, 5, 26 | 17480760 |
| 1, 161 | 8 | 1, 3, 120 | 1680 |
| 1, 161 | 1680 | 1, 3, 120 | 8 |
| 1, 17 | 120 | 1, 161, 1680 | 3 |
| 1, 721 | 8 | 1, 15, 528 | 32760 |
| 1, 5617 | 8 | 1, 120, 4095 | 1974024 |

The positive inputs on each of these seven curves are also classified at every height. In the order of the table they are {1,609960,20720703}, {1,5,26}, {1,3,17,120}, {1,3,19,120}, {1,161,1680}, {1,15,528}, and {1,120,4095}. The independent pair-of-fields checks use 96,883 orbit pairs in total. Run node replacement-fibers.mjs to reproduce them.

Run node retained-mark-completions.mjs in this directory for the summary. The optional --rows argument emits the complete three-mark projections and the chosen four-mark reductions.
