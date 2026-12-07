# Axis 913 cannot attain weight twelve under the sample 323 D112 assignment

In the W102 sample 323 construction with D112 = 1637, no completion realizes a maximal short at projective axis 913. The maximum possible weight at an axis is twelve. The conclusion therefore bounds the weight of 913 by eleven under this assignment.

The earlier 925,771-plane census and simultaneous-pencil test leave 3,351 native group rows with 3,350 distinct marked planes in 37 required groups. A mark consists of a vector plane with its four local short axes. The latest physically certified D112 exclusions remove three rows from the previous simultaneous catalogue. The complete signed and coordinate inputs and the hashes used by the two searches are recorded in the [machine receipt](complete-native-obstruction.json). [Original local classifications](pivot-913-all-singleton-receipt.json) · [Cold reproduction](unpack-913-research.py)

Five groups have one possible plane geometry. Their possible four-short markings yield exactly six joint assignments on four planes. The independent checker derives these from the complete catalogue. A completion must include one of them.

Each search extends such an assignment by choosing a mark for an uncovered group. Distinct selected planes cannot share an ordinary axis. Every selected short must be disjoint from all ordinary axes, and no three shorts can be collinear. Two distinct ambient planes meeting in two marked shorts would share their entire four-point projective line, including its ordinary axes, which violates the ordinary-axis condition. If a selected mark belongs to two obligatory groups, selecting it satisfies both. Two different marks for the same group would occupy its same compulsory ordinary direction.

At a search node the program selects a remaining group with the fewest legal markings. It follows every remaining marking or closes the branch when a required group has none. A hypothetical completion selects at least one branch at each step. The forward solver keeps a bitset of surviving markings and deletes newly forced conflicts from the secants through selected shorts. The separate verifier computes legality from the entire selected configuration and scans marks in reverse order. It derives all six compulsory cases independently and uses the opposite tie rule. Both searches exhausted each case under the indicated budgets.

| Compulsory case | Forward nodes | Independent nodes |
| --- | ---: | ---: |
| 1 | 519,149 | 520,888 |
| 2 | 494,521 | 487,303 |
| 3 | 391,079 | 395,665 |
| 4 | 745,326 | 759,461 |
| 5 | 650,400 | 660,538 |
| 6 | 433,405 | 443,096 |
| **Total** | **3,233,880** | **3,266,951** |

The positive 24-group construction remains a valid partial packing. Thirteen further groups would be required. The two finite exhaustion results prove that every selection for these 37 groups fails with this pivot. Different possible maximal axes and the full D112 branch remain under investigation. [24-group witness](repair-positive-a.json) · [Forward search](exhaust-native-prefix.cpp) · [Independent original-coordinate search](check-native-cover.cpp)
