# Positive integral normalizations of six marked curves and three negative fibers

For the rank-five Sadowski specialization at $t=9932$, the full signed generator-word ball of radius 14 and all four rational two-torsion translates has 354,091 finite abscissas. Across all rational origins, both orientations and every choice of branch pole, only the original primitive triple $(1,119191,1183924204)$ retains two or more distinct positive integer inputs. It retains exactly the five marks $9932,18704,39729,189881,222743219182025507229956$ in this pool. The index considered 15,672,200,446 pairs, performed 16,106,988 gcd tests and found 15 necessary edges. The unabbreviated pairwise algorithm independently agreed at radius four.

At each of $t=100831,20997716,213158159,44389163164,450616248767$, three supplied independent points at signed radius 10 give 3,123 abscissas and 1,216,020 prospective pairs. Only the original triple, with its five known positive inputs, survives in each case. The five raw input records contain the actual rational points. The scope is the supplied subgroup and the stated radius.

For the negative fibers, the corresponding bounded searches found zero normalizations preserving two positive marks.

| Parameter | Explicit generators | PARI rank bounds | Radius | Finite abscissas | Possible pairs |
| --- | ---: | --- | ---: | ---: | ---: |
| −4 | 3 | 3 to 3 | 14 | 8,179 | 8,353,828 |
| −689 | 3 | 3 to 3 | 12 | 5,251 | 3,441,376 |
| −6988 | 3 | 4 to 4 | 8 | 1,667 | 345,696 |

An independent finite divisor search exhausts *every* rational origin that preserves even one mark from the six designated inputs and their two-torsion translates. At 9932 it keeps exactly the original triple and its reflection $(c-b,c-1,c)$. At each of the three negative parameters it keeps exactly the reflection, up to coordinate ordering. Each reflection retains $x=16c-8$. The change $x_{\rm old}=-z/(1+cz)$ multiplies the source square by $(1+cz)^4$. Its factors at the new marked input have square roots $|48t^2+52t+11|,|4c-3|,|4c-1|$. Full square roots and all rational origin counts appear in the single-mark results.

The all-height orbit theorem and the uniform norm-one unit are in the adjacent [two-torsion proof](../torsion-orbit-bound/Orbit.md). For the 9932 reflection, the top two factors are coprime for every input. The squarefree kernels of $(c-1)x+1$ and $cx+1$ divide $b-1$ and $b$, respectively. The kernel of $(c-b)x+1$ is their product. Reduction at the prime powers dividing the three coefficients eliminates 63 of 64 candidate kernel pairs. Thus every integer product-square input on this reflection makes **all three factors individually square**. The kernel ledger gives an explicit obstructing modulus for every excluded pair. PARI computes order regulators 22.2783947152 and 32.8682313942 in the two shortest pair fields. The eight rational isogeny classes listed in the PARI ledger each contain just one curve with all three rational two-torsion roots. The other three representatives in each class have exactly one rational root.

For an exact replay of the pair index, write a reduced source abscissa as $v=N_v/D_v$. An admissible origin $o$ has scale $h=\operatorname{lcm}_{\mathbf Q}(o-e_i)$ and slopes $h/(o-e_i)$. A pair can survive only if $o=e_k+g_k/(Lq)$ for each branch root, where $L=\operatorname{lcm}(D_v,D_w)$ and $g_k=\gcd(N_v-D_ve_k,N_w-D_we_k)$. For a second root $j$, put $D=L(e_k-e_j)$, and divide $(g_k,g_j,D)$ by their common gcd to obtain $(a,b,d)$. Integrality requires $a+dq\mid bq$, hence $a+dq\mid ab$. Enumerating positive divisors and testing the congruence and range enumerates every possible $q$, even when the raw ceiling is enormous. Each surviving model is verified by exact integer products and square roots.

Use C++20/GMP and Python with SymPy. From this directory, run the following commands.

    python prepare.py
    python run_pair.py 14
    python split_pairs.py 10 nearby-input.txt
    python replay_edges.py nearby-input.txt.edges
    python single.py
    python kernels.py

The preparation script locates the source files from earlier W122 packets. Negative raw inputs can be passed to the same pair extractor and replayer at the radii in the table. The JSON pair-index summaries give root triple, prospective pairs, surviving edges, accepted origins, largest quotient ceiling, the models and inputs, and gcd tests, in that order. The raw PARI programs for regulator and isogeny checks run with PARI/GP 2.17. The bounded word searches leave points outside those balls open.
