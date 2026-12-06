# A four-exception obstruction on at least 95.41252 percent of inputs

For a periodic set of inputs of natural density at least

    17312355118219791648816690883837294241079546472238958611263708121624058944749216589930198328458527316478
    / 18144740042723920004521335974995173438894785020315768059116114992436313854905939853417355859362167390208,

a full modular cover of the admissible Fibonacci shifts requires at least four genuinely exceptional prime characteristics. Among even inputs the proved proportion is greater than 93.54595 percent and among odd inputs it is greater than 97.27910 percent. A characteristic is exceptional when its normalized true period d=T/gcd(T,6) contains two distinct odd prime divisors or is divisible by 4 times an odd prime.

## Mass used by the residue count

Write J_k for the old 21-field unconditional finite floor, in the 262144-point grid, and L_(k,s) for the certified smallest leaf bound on parity k and signature s in conditional-prefix/conditional-prefix-results.json. On each signature the full 21-field prefix has mass at least max(J_k,L_(k,s))/262144, because the unconditional J_k floor holds for all assignments and the direct L_(k,s) bound holds in its own fixed signature. All higher dyadic deletion charges used after J_k were absolute full-grid amounts. The independent refunds G_k at true periods 4096 and 6144 are 23473912327763566/2^60 and 23440926978930286/2^60 by dyadic-tail-repair/results.json. Thus in every signature the full dyadic survivor mass is at least

    β_k + G_k + max(0,L_(k,s) − J_k)/262144.

The census rounds the improvement down to the next multiple of 1/4096 before applying it. This deliberately weakens the proved measure. Each subsequent field/residue upper probability is obtained from the original finite histogram or restricted-label bound with that mass. The charges of unnamed fields and the disjoint CRT counting criterion are unchanged. The enumeration covers exactly the earlier 21 explicit characteristics with the 17 potential residual cofactor orders recharged by their established elementary frequency bound. Each input class is counted using the largest three distinct assigned probabilities and an exact union bound for the remaining cofactor-prime large-residue events.

The regular-family and higher-coordinate restrictions are those of THREE-EXCEPTION-RARE-RESIDUES.md. The uniform tail recovery in dyadic-tail-repair/THEOREM.md covers arbitrary restrictions of the binary support. The uncertainty identified in the older localization argument therefore does not enter this count.

## Reproducibility

The companion source three-exception-updated-census.mjs uses pinned inputs for the direct conditional leaves, dyadic refunds and original census. Run it in consecutive-periods with Node, g++ and GMP. The full original prime-support precomputation is rechecked by that command. The compact core JSON retains all 966 certified CRT products; the accompanying final result retains the denominator, both parity numerators and all 966 residual discounts. In a memory-limited environment the nine primary fields can be computed separately and their residue probabilities grouped by equal values before the unchanged outer count. This preserves all multiplicities of independent input residues.
