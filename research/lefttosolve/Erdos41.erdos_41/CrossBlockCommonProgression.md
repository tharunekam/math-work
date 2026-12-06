# A single progression for both blocks in the mixed four-relation group

Use the notation and universal abelian presentation G of CrossBlockFourRelationRank.md. Let b,c be comparable to n, and assume M=|2B+2C|≤Dn³. The following statements hold in G and in its torsion-free quotient. All implicit constants depend only on D and the two size comparisons.

1. The full mixed six-sumset satisfies |3B+3C|=O_D(n³), even though the only equations in the presentation were balanced two-plus-two collisions.
2. After translating the two colors independently, both B and C lie in a **single proper coset progression** of bounded rank and size O_D(n³). In the torsion-free model the finite subgroup is trivial. Every vertex then has an integer coordinate description using boundedly many common generators, with the whole coordinate box of volume O_D(n³). These are relations in the universal model and so persist under its homomorphisms.
3. The elementary dimension constant in the torsion-free model can be sharpened from sixth-power growth in K to O(K³(1+log K)) for comparable block sizes.

## Moving from balanced four sums to mixed six sums

Write S=B+2C and K=M/|S|. Choose a nonempty minimal-growth subset X⊆S for addition by B. Petridis' bound |X+3B|≤K³|X| and |3B|=binom(b+2,3) imply |X|≥|3B|/K³, a fixed positive proportion of n³. Also |X+3B|≤K³|S|=O_D(n³).

The elements of S have unique representations by one B vertex and an unordered pair of C vertices. Counting ordered pairs and averaging over the B vertex and one C vertex gives b₀∈B,c₀∈C and C₀⊆C with b₀+c₀+C₀⊆X and |C₀|≥|X|/(bc)≫_D n. Thus |3B+C₀|≤|3B+X|=O_D(n³).

For clarity, two elementary consequences of the minimal-growth theorem and Ruzsa triangle inequality are
```
|uB−vB| ≤ K^(u+v) |S|,
|U+tV| ≤ |U−U| (|U+V|/|U|)^t.
```
For the first use the triangle inequality through a minimal-growth X⊆S, bounding |uB+X| and |vB+X|. For the second choose Y⊆U of minimal growth under V. Apply the triangle inequality through Y to obtain |U+tV|≤|U−Y| |Y+tV|/|Y|. These arguments use nonempty sets only.

In particular |3B−3B|≪_D n³. With U=3B and V=C₀ the second formula gives |3B+3C₀|≪_D n³. Swapping the original colors gives |3C−3C|≪_D n³. Finally the pure three-sums of C₀ remain B₃-unique, so |3C₀|=binom(|C₀|+2,3)≫_D n³. Another triangle inequality yields
```
|3B+3C| ≤ |3B+3C₀| |3C−3C₀| / |3C₀| ≪_D n³.
```

Fix anchors b₁∈B and c₁∈C and put E=3B−3b₁ and F=3C−3c₁. Their respective translates contain B−b₁ and C−c₁ (specifically, both are subsets of E∪F). The set U=E∪F has size comparable to n³. Its doubling is bounded because |2E|, |2F| and |E+F| are all O_D(n³), the first two by the pure six-sum estimate and the third by the new mixed bound. The Green–Ruzsa theorem gives a single proper coset progression of bounded rank and size at most O_D(|U|) containing U. In the torsion-free quotient the original mixed four- and three-sum counts persist since the physical integer evaluation factors through that quotient. Thus the argument applies directly there as well. See B. Green and I. Ruzsa, *Freiman's theorem in an arbitrary abelian group*, https://arxiv.org/abs/math/0505198 .

## Improving the explicit rational rank estimate

Let d be the affine dimension of B in the real model, u=|3B| and s=|B+2C|. As before K=M/s. For any positive integer j use the full Matolcsi–Ruzsa inequality on X=3B and Y={3v:v∈B}. Since X⊂conv(Y),
```
binom(d+j,j) [u−jd/(j+1)] ≤ |X+jY| ≤ |(3+3j)B| ≤ K^(3+3j) s.
```
Here Y is a dilation by three and jY is its j-fold sumset. Since d≤b−1 and u=binom(b+2,3), the bracket is at least u/2. The product formula gives binom(d+j,j)≥(1+d/j)^j. Thus d≤j[K³(2K³s/u)^(1/j)−1]. Taking j=max(1,ceil(log(2K³s/u))) yields d≤e j K³. The symmetric statement holds for C. This estimate only uses the mixed four-term data and the three-sum uniqueness that was already available.
