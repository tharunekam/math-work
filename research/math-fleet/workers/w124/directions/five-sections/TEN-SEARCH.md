# Ten prescribed opposite sections

A construction with five disjoint projections and both signs on each can use no block secant to two groups. Each of its 130 prescribed secants consists of a triple in one group and three extra points on different outside directions. A full 143-block construction also needs its thirteen blocks at the remaining direction.

The first search used ten orbits of simultaneous translation modulo 13, two per focal group. In each group the focal triples were the two fixed cyclic STS(13) base triples. The other three points had different group labels and the extra direction 66 was unused. The lowest recorded score was five collisions between unordered pair orbits. This ten-row array is a search state with repeated pairs, not an incidence construction. No row can be credited as a full gluing unless the repeated pairs have been eliminated.

The exact repair program discarded four or five base rows and enumerated all replacements with the same anchored triples. Of 210 four-row deletions, 17 retained a conflict-free core; none extended. Of 252 five-row deletions, 56 retained a conflict-free core; none extended. These finite exclusions are specific to the ten-row array, the prescribed inner cyclic triples and the stated form of each extra point. A separate symmetry-breaking search let each of the 130 secants vary independently and use direction 66. Its best collision score in the stored trial was 55, counting each two rows that share a point pair once for that pair. A different approach is needed before these trials support a positive gluing of ten sections.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror ten.cpp -o ten
./ten 71 35 400000 replay-bases.txt
python3 -B replace.py ten71.txt 4
python3 -B replace.py ten71.txt 5
c++ -std=c++20 -O3 -Wall -Wextra -Werror repair.cpp -o repair
./repair repair-seed.txt 109 16 450000 replay-individual.txt
```
