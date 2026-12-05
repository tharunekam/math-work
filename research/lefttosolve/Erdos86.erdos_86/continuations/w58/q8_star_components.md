# The 682-edge components reached by changing one star or one template

Four released 682-edge eight-cubes generate 52 distinct labelled graphs by nondecreasing replacement of the edges at one vertex. Their complete single-star components have sizes 13, 6, 14 and 19 in the supplied labellings. The underlying start masks and source Git blob IDs are in *q8_starting_masks.json*. Isomorphism between different components was not tested. [Source witnesses](https://github.com/minamominamoto/c4free-hypercube/tree/b94577fd5e06e62e1c6895b7e4d2b0abeaea411b). [Published unrestricted range, 682–683](https://arxiv.org/abs/2611.27284).

Fix a vertex. Its eight incident edges are free choices, subject precisely to the pairs whose opposite two square sides are present. The C++ search checks every independent choice that preserves the degree, and every choice increasing it by one. A larger choice would contain a gain of one. At unchanged size, breadth-first traversal stores the full 1024-bit labelled graph. No gain occurred, and every discovered graph was processed. All 52 graphs passed a separate direct check of their sizes and all 1,792 faces.

From every one of these graphs, we next allowed any replacement on a direction or one of the other four bipartite boundary templates of *q7_template_firsthop.md*. Every optimum was 682. For each family there were four distinct changed labelled outputs across all starting graphs, all already in the 52-graph list. The union of star and template moves therefore also closes on these 52 labelled graphs when the edge count may only increase or stay constant. This result applies to the specified starting graphs and moves.

| Template | Templates per source | Source/template pairs | Pairs with a second optimum |
| --- | ---: | ---: | ---: |
| Direction | 8 | 416 | 4 |
| Corner | 112 | 5,824 | 56 |
| Selector | 672 | 34,944 | 504 |
| Majority | 224 | 11,648 | 168 |
| Four-axis | 840 | 43,680 | 840 |

The calculation freezes all other edges. On a touched square, exactly two moving edges conflict when the two frozen sides are both present. All maximum independent sets of the resulting bipartite graph are enumerated. The lifted graphs are checked directly. Arbitrary simultaneous replacements in entire directions are a different problem: multiple free directions can produce faces with four moving sides. The separate exact replays in *q8_two_axes.receipt*, *q8_two_axis_neutral.receipt*, and *q8_joint_three.receipt* use the 13-graph component from the original seed. They establish complete two-direction rigidity at 682 and rule out gains with any three free directions in that component.

~~~sh
c++ -std=c++20 -O2 -Wall -Wextra -Werror q8_star_component.cpp -o q8_stars
python3 -B q8_seed_components.py ./q8_stars q8_starting_masks.json regenerated.txt
cmp regenerated.txt q8_multi_stars.txt
for family in axis corner selector majority four
do
  python3 -B q8_boundary_search.py regenerated.txt "$family" "new-$family.txt"
done
c++ -std=c++20 -O2 -DCUBE_DIMENSION=8 q7_two_axes.cpp -o q8_pair_search
./q8_pair_search q8_star_component_masks.txt --local-masks
python3 -B q8_two_axis_neutral.py q8_star_component_masks.txt
python3 -B q8_joint_directions.py q8_star_component_masks.txt 3
~~~
 
