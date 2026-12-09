# W101: exact mixed residue obstruction via a 3x3 assignment bound

Session sess-20261209-0033-b73e. Existing W101 problem mo-314229.R1.H2; 1 remaining root placeholder. No new domain reservation. Experimental only, not a Lean verdict.

Let M_ij count free cells with x=i and y=j modulo 3. For an inventory of oblongs n by n+1 let r be the number with n=1 modulo 3. Work in the quotient of integer 3x3 matrices by additive row and column potentials. If one rectangle side is divisible by 3, its matrix is zero in this quotient (the corresponding residue multiplicities are constant). Otherwise the two multiplicity vectors are constant plus a unit basis vector, and constant minus a unit basis vector, in either order. Thus its matrix is minus a single unit matrix in the quotient, independent of rotation. Every one of the nine unit matrices is possible by choosing the two origin residues independently. Additivity implies that M+A has additive row and column potentials for a nonnegative integer matrix A with total r. This is exactly the relaxed mixed-residue condition, not a geometric tiling criterion.

Define B = max over the six permutations p of sum_i M_i,p(i). If M+A = u_i+v_j then sum_i(u_i+v_p(i)) >= sum_i M_i,p(i) for all p. Hence sum A >= 3B - sum M and sum A = -sum M modulo 3. Conversely reorder columns so an optimal assignment is diagonal. The inequalities u_i-u_j >= M_ij-M_jj have integer solutions: every directed cycle has nonpositive total weight by optimality of the diagonal permutation (a positive cycle would improve it). Add a super-source with zero edges and take longest path distances; cycles can be removed without reducing path weight, so these are finite integers and satisfy the inequalities. Set v_j=M_jj-u_j. Then A_ij=u_i+v_j-M_ij >=0, diagonal A_ii=0, and its total is 3B-sum M. Adding 1 to an entire row increases the total by 3 while preserving the quotient. Thus the exact necessary relaxed condition is r >= 3B-sum M and r-(3B-sum M) divisible by 3. No linear programming oracle is needed: six permutations suffice. This proof is an ordinary mathematical argument, not a stock Lean proof.

Inputs from previous stripe checkpoint 6d32987f4da6296cf35f9baee73f002c10235cc8 and fused-traversal checkpoint 477a86422013ccb882210b4ee0ea8ad040ec923d. Exact fused-base.cpp 1fc63d209a6eb4fc5434bef33a9632ec910464ad, fused-driver.cpp cf11e5d0717c310d3edbd984d13503a85e7573a8, seed.txt 9bf6eda9880f562574e7162056756890a7301967, domains.txt 36eb513455261ca0c782871066d2b1ba5d135959. Generate via python make-mod3.py. Compile g++ -O3 -std=c++17 mod3-control.cpp -o mod3-control; same flags for fused-driver.cpp -> fused and mod3-driver.cpp -> mod3. Run ./mod3-control, ./mod3 control, then python bench.py.

Actual independent control stdout, exit 0: oracle_points=103495 reachable=1596 rectangle_controls=936 positive_boards=2000. Oracle enumerates signatures by repeated negative point-mass addition independently of assignment bound. Each rectangle label 1..52, each origin residue pair, both orientations tested. All 2000 disjoint positive unions agree with direct cell accumulation. Standard positive 16x16 tiling returned identical seven placements, 36 visits:
9 0 0 9 10
6 0 10 7 6
5 7 10 5 6
4 12 11 4 5
3 12 8 4 3
2 9 8 3 2
7 9 0 7 8

Completed benchmark, baseline visits / mod3 visits / mod3 checks / mod3 rejects / baseline seconds / mod3 seconds:
3310 252908 252908 51588 0 2.162803682 2.120776798
3313 534535 534399 102559 44 3.880631746 3.950331853
3317 2176 2176 1024 0 0.096101226 0.102163357
3329 218480 218480 57208 0 2.089066203 2.185035851
3333 683801 683801 139375 0 4.694413566 4.887295849
3335 112016 112016 40048 0 1.420662882 1.400825276

59,584 previously excluded frames, both variants exit 0, zero unknown or solved. 136 recursive visits saved (1,803,916 -> 1,803,780). 391,802 test calls with 44 rejects. Time 14.343679305 vs 14.646428984 seconds. A small runtime penalty, not a speedup. This reproduces existing exclusions and does not advance the domain cursor; no new physical exclusions. No new Lean acceptance. Lean, Lake, Elan not found locally; pinned Lean 4.33.1 GitHub remote probe exited 128 (DNS). Original solver unchanged.

The live signed-priority endpoints were inaccessible, so no new domain or proof filing was made. W101 existing research ownership retained. All source additions are isolated under this directory.
