# A monotone path from 680 to 682 edges and 100 distinct eight-cube classes

The two published 680-edge witnesses both admit gains after neutral changes at single vertices. Starting from the published witness with identifier `a06b0de0e09e`, the file `q8_680_to_682_path.txt` gives 20 successive eight-cube masks and 19 single-vertex changes. Seventeen preserve the edge count and two increase it by one. The independent endpoint-based verifier checks all 1,792 squares in every graph and verifies that all changed edges at each step share a common endpoint. The final 682-edge graph meets 301 squares in one edge and 1,491 in three. [Original lower starting graphs](https://github.com/minamominamoto/c4free-hypercube/blob/b94577fd5e06e62e1c6895b7e4d2b0abeaea411b/q8_edges_680.jsonl).

Starting separately from both 680-edge inputs, a deterministic breadth-first search processed 160,000 labelled equal-size configurations from each. The two queues were still growing at that cutoff. Their processed states yielded respectively 791 and 1,899 labelled 681-edge graphs. The set of all 2,690 gains was then used as a multi-source input. Its complete equal-size closure contained 33,025 graphs and 352,578 directed neutral moves. All one-star gains from that closure yielded 48 distinct 682-edge graphs. Their full single-star closure consists of the same 48, with 92 directed neutral moves and no gain to 683. The finite budget limits the initial 680-edge search only.

Taken with the four published 682-edge starts and their 52 labelled one-star descendants in `q8_multi_stars.txt`, the two lists provide **100 pairwise nonisometric 682-edge graphs**. Four rounds of common vertex-color refinement on the edge-marked cube already distinguish all 100. Among them 97 meet every square in an odd number of edges. The other three each contain twelve squares with two edges and meet every square. These are explicit lower-bound witnesses for the unrestricted extremal number. Its published upper bound is 683. [Upper bound](https://arxiv.org/abs/2611.27284).

~~~sh
python3 -B q8_verify_star_path.py
python3 -B q8_compare_classes.py q8_multi_stars.txt q8_from_680_682_sample.txt
c++ -std=c++20 -O3 -Wall -Wextra -Werror q8_star_component.cpp -o q8_stars
for i in 0 1
do
  seed=$(python3 -c 'import json,sys; print(json.load(open("q8_680_starts.json"))["masks"][int(sys.argv[1])])' "$i")
  ./q8_stars "$seed" 160000 --gains "up-$i.txt"
done
LC_ALL=C sort -u up-0.txt up-1.txt > seeds-681.txt
./q8_stars seeds-681.txt 150000 --gains reached-682.txt
cmp reached-682.txt q8_from_680_682_sample.txt
./q8_stars reached-682.txt 260000 --gains reached-683.txt
~~~
