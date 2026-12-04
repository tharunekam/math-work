# Exclusion of the diameter word 2202201101110

Consider the thirteen-endpoint case of a hypothetical eighteen-site configuration with eight distances. Under the [two-component angular and rank model](../matching_rigidity/thirteen_large_pair.md), the partition (6,7), shape J=(0,1,2,3), removed set K=(0,3), and subangle word 2202201101110 are impossible. This result concerns one word only.

Number the hull sites 0 through 12 in the original cyclic order. Write D(i,j) for the squared distance with diameter normalized to 1. Write x,y for the half-angle tangents of the two increasing positive angle labels. In particular 0<x<1/5 and y>0, since the nine positive subangles sum to less than π. The fixed rank two shared by D(0,1) and D(6,8) gives, after clearing the positive half-angle denominators,

    (x²y−2x−y)(3x²y−2x+y)=0.

The first factor is negative in this range. Thus y=2x/(1+3x²). Substituting this expression makes every internal squared length a rational function of x. Ranks 1,2,3,7,8 have respective internal representatives 67,01,02,07,06 (each pair listed by its two sites). The [exact verifier](verify_six_seven_220.py) embeds the word's 156 rank digits from the [generated (6,7) list](../matching_rigidity/thirteen_six_seven_working_ranks.txt) and reconstructs its two local cosine frames.

For four sites in the listed order take their six ranks in lexicographic pair order. For (0,1,6,12) the alternatives are (2,8,{1,2},8,3,7). For (2,7,8,9) they are (8,8,7,1,{2,3},{1,2}). Test all two and four assignments in these separate finite disjunctions using the established [mixed four-site Gram determinant](../matching_rigidity/thirteen_five_eight.md). After substitution, the verifier uses exact rational polynomial root counts on (0,1/5) for every nonidentically zero numerator, discarding endpoint factors x. The only surviving assignments, respectively, are

    (2,8,2,8,3,7) and (8,8,7,1,2,1).

Now both sites 9 and 12 of the second component have known squared distances to three noncollinear anchors in the first component: 9 to (2,7,8), and 12 to (0,1,6). Their placements in that shared frame are forced by differences of squared distances. In detail, let G be the Gram matrix of vectors from 0 to 6 and from 0 to 1 and let U_i contain the scalar products of the vector from 0 to i with those vectors. For a site k knowing its distances to anchors a,b,c, the two equations with v=b,c are

    (U_v−U_a)^T G^(-1) U_k = (D(0,v)−D(0,a)+D(k,a)−D(k,v))/2.

Their system and G are nonsingular by the no-three-collinear condition. The squared distance between the reconstructed 9 and 12 must equal their already known internal distance. The resulting difference factors exactly as

    −(3x²−1)²(27x²−1)(9x²−12x+1)(9x²+12x+1) / ((x²+1)(9x²+1)^4).

Only x=√3/9 or x=(2−√3)/3 remain in the allowed interval. The first gives D(0,2)=9/7>1. The second gives D(9,12)=(10−4√3)/13 and D(0,2)=(4+√3)/13. Since 5√3>6, D(9,12)<D(0,2), contrary to the rank interval [3,4] for the former and fixed rank three for the latter. This excludes both fibers. Replay with ordinary Python, SymPy and assertions enabled:

    python -B verify_six_seven_220.py
