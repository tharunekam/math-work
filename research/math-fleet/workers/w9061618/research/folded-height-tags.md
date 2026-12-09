# A smaller digit for every residue alphabet of size at least four

The three straight arithmetic progressions with steps 1, M and M+1 have the smallest possible common radix among three increasing arithmetic progressions. If the two smallest steps u≤v were both below M, the mixed pairs (v,0) and (0,u) would collide. The third step must differ from the second, forcing the largest step to be at least M+1 and the carry-free radix at least 2M²−1.

A nonlinear third class reduces the radix to 2M(M−1)+1 for every M≥4. Choose h coprime to M with M≤2h and h≤M−2. Use the tags h*r, M*r and a third map that sends r to r when r<h and to M*h+r otherwise. The third map preserves r modulo M. Its two clusters have individual widths smaller than h, and their gap exceeds the entire span of the first class. Each mixed sum therefore identifies its two input residues. The proof supplies h for every M≥5 other than six and gives explicit finite tables for four and six.

An independent replay checked 65,843,436 ordered mixed decodings for all 317 moduli from four through 320. It also tested 4,598,121 increasing slope triples. A separate exact finite search normalized each possible set by translating its minimum to zero, deduplicated its positive difference mask, and searched all triples of pairwise-disjoint masks. The unrestricted minimum diameters for M=2,3,4,5 are exactly 3,8,12,20.
