# Refined four-node joint-chord quadrature, all ranks

For P(u)=prod_i(a_i+(b_i-a_i)u)^L_i with 0<=a_i<=b_i<=1, integer L_i>=0, use
Q(P)=[5437(P(15/166)+P(151/166))+6983(P(61/166)+P(105/166))]/24840.
Then integral_0^1 P >= Q(P) >= the previous four-node rule.

Proof: P((1+x)/2) has nonnegative coefficients, and all measures are symmetric probabilities. For j>=1 the new even moment is
M_j=(5437*4624^j+6983*484^j)/(12420*6889^j).
The old one is O_j=(184*121^j+167*4^j)/(351*196^j), uniform U_j=1/(2j+1).
Exact cross multiplication gives M_1=O_1=U_1=1/3, O_2<M_2<U_2, and the outer contribution 5437*4624^3/(12420*6889^3)>O_3. For j>=2, M_(j+1)<= (4624/6889) M_j and (4624/6889)*(2j+3)/(2j+1)<=32368/34445<1, hence M_j<=U_j. For j>=3, O_(j+1)<=(121/196)O_j, whereas the new outer contribution multiplies by 4624/6889>121/196. Induction gives M_j>O_j for all j>=3. Summing coefficients proves the rule without a degree cutoff.

The new nodes were found by a rational grid search. Replace the predecessor four-node rule only, keeping all other certified alternatives, construction probabilities, priorities and repair orbits fixed. Directed interpolation, powers, products and weighted quadrature all round down. Although exact real moment domination is pointwise, rounded estimator values need not dominate pointwise; retain the stronger final certificate if a replay loses.

Replay using the pinned predecessor JS and three data inputs in the receipt, parse the final JSON blocks of the markdown inputs, filter prior.results to r=14,g=6, run refinedReplay(source,prior,prev,local,[-1]) and refinedMomentRegression(). Exact replay yields d(20,14)>=999165554030904675467810318134/10^30, gain 31434130271240/10^30, 326 rule wins and 689224 node-class evaluations; 201 exact moment indices checked. No exact unrestricted density or root proof.
