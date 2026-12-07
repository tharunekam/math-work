# Exact cyclic-rank and double-fibre replays

The general proof is recorded at 58fd1a8db76228c41735348ad78218e8531038c9. The two scripts in this folder use only integer coordinates and exact squared distances. Their outputs are preserved in accompanying JSON files.

Across 39 integer models the general replay checked 24,107 representative directed observer-pair rotation classes, corresponding to 56,662 actual ordered pairs. It inspected every one of 708,956 cyclic starts; 72,049 contained one of their observers, and 612,720 were valid with rank-change sum at most 16W/m. The largest model had 73 sites and the largest core had 64. It verifies the cyclic total variation for every observer, the valid low-cost fraction separately for each pair, the injection into normalized coordinates, and the explicit sixth-power bound. Normalized vectors are stored by dot product and determinant against the first circle site. This equals the unique normalized coordinate vector multiplied by the fixed positive radius.

The specially constructed 39-site example exhibits two genuinely different low-cost normalized configurations with the same six measurements, even when one observer per occupied positive radius is selected. The common circle is the radius-845 integer rescaling of the 36 lattice sites of norm square 4225, with the single site 13(−60,−25) removed. The first observer pair is (637,494),(1235,130); the second is (−925,−530),(−435,−30). Their four squared radii 649805,1542125,1136525,190125 are distinct. The cyclic core triples, each consecutive in the complete selected core, are

    (845,0), (819,208), (780,325);
    (−845,0), (−819,−208), (−728,−429).

Both six-tuples, given as squared-distance pairs, are (287300,169000), (114920,179140), (49010,245050). Their four signed changes in the same globally sorted squared-label palette are −11,3,−6,4. Thus both starts are short (35·24≤16·170). This example rules out assuming each admissible short coordinate triple identifies a unique normalized configuration. The general rigidity argument only requires the uniform finite bound 4374.

Construction before multiplying by 13: reflect in the chord through (65,0) and (63,16), whose equation is 8x+y=520. The reflection of (56,33) is (328/5,171/5). Its perpendicular bisector with (60,25) has equation 14x+23y=1560. Put both original observers on that line, reflect both and rotate their frame by π. This preserves the six measurements while changing their two positive radii.
