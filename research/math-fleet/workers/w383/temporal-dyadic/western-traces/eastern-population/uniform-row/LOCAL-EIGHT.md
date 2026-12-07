# Recurrence on an arbitrary interval with eight exceptional sites

Let I=[w,w+n) be a spatial interval. Count by F the black sites on the terminal row in I that were white throughout the preceding h observations, and by M all terminal black sites in I. For s≥90, P=2^s, H=2s(P+1)+2 and h≥4P(H+2), the local charging argument gives

    sF ≤ 60M + 8s.

If I has initial black sites, take its first and last such sites c and d. Every long gap [c′,d′) between them has length at least 2(h−r+1), where r=floor(3s/8). Its entire charging window [d′−h,d′−h+H) belongs to that gap because its length is at least h and H≤h. The verified far-gap inequality bounds s times its arrivals by twelve times the population of its charging window. These windows are disjoint.

Every arrival in a short gap is early by the verified short_gap theorem. Each early arrival forces more than s/24 terminal black sites at distances 1,3,…,1+2 floor(r/9) to its east. Each black site receives at most two charges. The early arrivals unable to make all their charges inside I occur in its last 1+2 floor(r/9) sites, at most two arrivals by the white-wall spacing theorem. The total internal cost is therefore 60M+2s.

The two pieces of I before c and after d are initially blank. Every initially blank interval lies in one initial white gap and has at most three arrivals at any given time. For infinite or one-sided initial configurations, crop the row far outside the past cones through h and force two distant black endpoints before identifying the adjacent endpoints of this gap; every observation used in counting F is preserved. Initially black endpoints themselves cannot be first arrivals once h>0. Thus the two exterior pieces contribute at most 6s. When I starts entirely white, its one blank gap gives F≤3 directly.

An additive term is necessary. In a frame following a black rightmost front, the update fixes bit 0, toggles bit 1 by bit 0, and toggles bit j+2 by the OR of bits j and j+1. The update is bijective on each finite prefix. At any chosen time h one can prescribe black at the rightmost front and white on any prescribed number of cells immediately to its west. The initial prefix can be continued by white cells on the west to obtain a finite seed. The terminal front is a first arrival and stands alone in an arbitrarily wide spatial interval. This shows why no uniform multiplicative bound on such windows can hold without a population condition.

The native theorem LocalRecurrence.interval proves the earlier endpoint term 60(4h+2). This note records the stronger mathematical deduction and its independent endpoint review. The registered fixed-center temporal density remains open.
