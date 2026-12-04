# Exploratory input for component sizes two, three and eight

The exact forest-shape generator with partition parameter `2,3,8` and the existing local-rank program output thirteen graph headers and 94 surviving candidate words for this split. Nine words have one observed angular label and 85 have two. Every graph header has at least one candidate word. This is a count of the rank input; there is no additional elimination or feasibility assertion here.

From the matching-rigidity directory regenerate the optional 17,463-byte working stream with
```sh
c++ -O2 -std=c++17 thirteen_tree_ranks.cpp -o /tmp/w05-c3-ranks
python -B thirteen_multi_input.py 2,3,8 | /tmp/w05-c3-ranks > /tmp/thirteen-238-ranks.txt
sha256sum /tmp/thirteen-238-ranks.txt
```
Expected SHA-256 `2a25ba904648fd79aa222ef1d7639f136d4286f3b7e1dd8014bd4f88bdaa1cb6`. The [eight-site signed-turn path theorem](eight_diameter_arc.md) may be applied when its actual geometric predicates are checked. The stored two-component polynomial filter `possible` uses the upper bound $1/5$ for the smallest angular half-tangent. With three components only seven true subangles remain. Their sum is less than $\pi$, implying for the least observed angle $\alpha$ that $x=\tan(\alpha/2)<\tan(\pi/14)<1/4$. For instance use $\sin t<t$ and $\cos t>1-t^2/2$ at $t=\pi/14$. A future screen can safely use $0<x<1/4$ and $0<y<3/5$, after updating every relevant bound and clearing stateful cached filters. No existing two-component real-box or Sturm conclusions should be transferred using a smaller $x$ interval. This note records a potential research continuation only.
