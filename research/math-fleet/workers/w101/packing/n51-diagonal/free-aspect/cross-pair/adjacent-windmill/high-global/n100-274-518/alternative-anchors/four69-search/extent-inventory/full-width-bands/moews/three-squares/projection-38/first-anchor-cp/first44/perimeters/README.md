# Perimeters for the first 376-square complement

The coordinates one directory up place 37 of the 38 required oblongs. Four nearby wall sequences close in 119 distinct ways after choosing tile orientations while keeping each corner shared by its two walls. An exact interior search exhausted these 119 perimeters in 2,000 nodes.

In the first census, the three noncorner labels of each wall can appear in any order. The 1,296 combinations yield 45,696 geometrically compatible closed perimeters. Their 973,400 interior search nodes gave zero completions. In the second census, the wall order is fixed, and either one pair or two disjoint pairs of labels may exchange roles. All labels in the target inventory are available. Exactly 632 exchange families pass the four side-sum bounds. Their 38,565 compatible perimeters exhausted in 1,114,954 nodes. The two censuses can share perimeters.

The interior solver allows every unused tile any integral coordinates and either orientation. It checks that every empty span on every row and column can be composed of distinct available tile lengths. At an empty corner with occupied neighbors on both exterior sides, the covering tile must place the corresponding corner there. The search branches over all tiles and orientations that fit at the corner with fewest choices. Every reported search finished within its node limit. Other perimeter inventories remain open.

Run `node replay.mjs` to recompute the censuses. The replay first reconstructs 24 distinct partially hidden physical 350- and 282-square tilings and checks every one of their 2,424,288 cells. The search uses the first-choice near-layout only to order branches. Its input is committed at b6bb881ca8af6c2104fc993d4acce80b6e70cf52.
