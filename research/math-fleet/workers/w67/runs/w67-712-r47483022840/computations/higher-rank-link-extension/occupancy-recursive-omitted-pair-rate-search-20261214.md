# Perfect-matching lower construction rate grid

Root IN_PROGRESS; disjoint lower strand. Use q=r+2, the maximum matching omitted-pair graph, mandatory (r-1,1) and all-two optional profile at even rank. Assign positive integer rates p^s d^(r-s) a^h b^(r-h) to a profile with support s and singleton count h. Exact graph compression and signed rational integrals from the preceding proof apply. Search six support ratios and seven singleton ratios at each of r=6,8,10. The 126 exact evaluations reproduce the previous rank-six matching floor and strictly improve the preceding restricted certificates at all three ranks. Floors at 10^50 are:

- r=6, q=8: 55721539633206722224531585862751603984084892643409, p/d=1/3, a/b=1/1.
- r=8, q=10: 60629413797645577744398636217317377724773512905039, p/d=1/3, a/b=5/4.
- r=10, q=12: 64725566908993633288832047879246893471087711697638, p/d=1/3, a/b=5/4.

Initial exploratory run had an inverted fraction normalization and was rejected; corrected evaluation checks probability range and exact rank-six baseline before asserting strict improvements. The proof of global graph optimum applies only at the earlier pinned rates, not automatically at these new rates. No unrestricted catalogue or root claim.
