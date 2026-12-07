import SevenAllProjections
import SevenHeavyBounds
import SevenClass

namespace Erdos142Interval90.SevenProjection
open FourTermInterval Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem exclude_of_sources
    (h219 : Alternatives 219 21 words219)
    (h311 : Alternatives 311 21 words311)
    (h461 : Alternatives 461 21 words461)
    (h571 : Alternatives 571 21 words571)
    (h679 : Alternatives 679 21 words679)
    (h791 : Alternatives 791 21 words791)
    (h795 : Alternatives 795 21 words795)
    (h797 : Alternatives 797 21 words797)
    (h819 : Alternatives 819 21 words819)
    (h822 : Alternatives 822 21 words822)
    (h870 : Alternatives 870 21 words870)
    (h917 : Alternatives 917 21 words917)
    (h1133 : Alternatives 1133 21 words1133)
    (h1181 : Alternatives 1181 21 words1181)
    (h1191 : Alternatives 1191 21 words1191)
    (h1205 : Alternatives 1205 21 words1205)
    (h1325 : Alternatives 1325 21 words1325)
    (h1337 : Alternatives 1337 21 words1337)
    (h1351 : Alternatives 1351 21 words1351)
    (h1355 : Alternatives 1355 21 words1355)
    (h1358 : Alternatives 1358 21 words1358)
    (h1385 : Alternatives 1385 21 words1385)
    (h1457 : Alternatives 1457 21 words1457)
    (h1590 : Alternatives 1590 21 words1590)
    (h1635 : Alternatives 1635 21 words1635)
    (h1638 : Alternatives 1638 21 words1638)
    (h1644 : Alternatives 1644 21 words1644)
    (h1733 : Alternatives 1733 21 words1733)
    (h1740 : Alternatives 1740 21 words1740)
    (h1829 : Alternatives 1829 21 words1829)
    (h1834 : Alternatives 1834 21 words1834)
    (h2103 : Alternatives 2103 21 words2103)
    (h2265 : Alternatives 2265 21 words2265)
    (h2277 : Alternatives 2277 21 words2277)
    (h2331 : Alternatives 2331 21 words2331)
    (h2403 : Alternatives 2403 21 words2403)
    (h2439 : Alternatives 2439 21 words2439)
    (h2443 : Alternatives 2443 21 words2443)
    (h2451 : Alternatives 2451 21 words2451)
    (h2457 : Alternatives 2457 21 words2457)
    (h2505 : Alternatives 2505 21 words2505)
    (h2506 : Alternatives 2506 21 words2506)
    (h2587 : Alternatives 2587 21 words2587)
    (h2589 : Alternatives 2589 21 words2589)
    (h2631 : Alternatives 2631 21 words2631)
    (h2638 : Alternatives 2638 21 words2638)
    (h2643 : Alternatives 2643 21 words2643)
    (h2650 : Alternatives 2650 21 words2650)
    (h2674 : Alternatives 2674 21 words2674)
    (h2701 : Alternatives 2701 21 words2701)
    (h2702 : Alternatives 2702 21 words2702)
    (h2710 : Alternatives 2710 21 words2710)
    (h2764 : Alternatives 2764 21 words2764)
    (h2858 : Alternatives 2858 21 words2858)
    (h2865 : Alternatives 2865 21 words2865)
    (h2968 : Alternatives 2968 21 words2968)
    (h3130 : Alternatives 3130 21 words3130)
    (h3155 : Alternatives 3155 21 words3155)
    (h3174 : Alternatives 3174 21 words3174)
    (h3178 : Alternatives 3178 21 words3178)
    (h3211 : Alternatives 3211 21 words3211)
    (h3241 : Alternatives 3241 21 words3241)
    (h3267 : Alternatives 3267 21 words3267)
    (h3270 : Alternatives 3270 21 words3270)
    (h3274 : Alternatives 3274 21 words3274)
    (h3276 : Alternatives 3276 21 words3276)
    (h3349 : Alternatives 3349 21 words3349)
    (h3363 : Alternatives 3363 21 words3363)
    (h3397 : Alternatives 3397 21 words3397)
    (h3468 : Alternatives 3468 21 words3468)
    (h3480 : Alternatives 3480 21 words3480)
    (h3591 : Alternatives 3591 21 words3591)
    (h3621 : Alternatives 3621 21 words3621)
    (h3626 : Alternatives 3626 21 words3626)
    (h3633 : Alternatives 3633 21 words3633)
    (h3668 : Alternatives 3668 21 words3668)
    (h3729 : Alternatives 3729 21 words3729)
    (h3736 : Alternatives 3736 21 words3736)
    {s : Nat → Bool} (free : Free s 90) (left : 21 ≤ count s 0 45)
    (right : 20 ≤ count s 45 45) (seven : count s 45 12 = 7) : False := by
  obtain ⟨core, member, back⟩ := classify free seven
  simp only [cores, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, empty, _⟩ := covers439 h311 free back left
    cases empty
  · exact SevenHeavy.C475.excluded (covers475 h219) free back left right
  · obtain ⟨_, empty, _⟩ := covers695 h679 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers743 h679 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers823 h311 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers827 h571 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers871 h870 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers878 h870 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers883 h819 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers919 h791 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers923 h795 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers925 h797 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers935 h679 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers947 h819 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers949 h917 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers950 h822 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1255 h1191 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1261 h1133 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1335 h311 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1339 h1337 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1383 h1351 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1387 h1355 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1389 h1133 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1390 h1358 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1437 h1181 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1447 h1191 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1453 h1325 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1461 h1205 free back left
    cases empty
  · exact SevenHeavy.C1465.excluded (covers1465 h1337) free back left right
  · obtain ⟨_, empty, _⟩ := covers1479 h1351 free back left
    cases empty
  · exact SevenHeavy.C1483.excluded (covers1483 h1355) free back left right
  · obtain ⟨_, empty, _⟩ := covers1485 h461 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1486 h1358 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1591 h1590 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1595 h571 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1639 h1635 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1646 h1638 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1651 h1635 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1654 h1638 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1693 h1181 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1703 h679 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1717 h1205 free back left
    cases empty
  · exact SevenHeavy.C1735.excluded (covers1735 h1733) free back left right
  · obtain ⟨_, empty, _⟩ := covers1742 h1740 free back left
    cases empty
  · exact SevenHeavy.C1756.excluded (covers1756 h1740) free back left right
  · obtain ⟨_, empty, _⟩ := covers1763 h1635 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1765 h1733 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1766 h1638 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1815 h791 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1819 h795 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1821 h797 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1831 h1829 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1835 h1834 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1837 h1325 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1838 h1834 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1843 h819 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1845 h1829 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1846 h822 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1849 h1337 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1850 h1834 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1863 h1351 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1870 h1358 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1891 h1635 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1893 h1829 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers1894 h1638 free back left
    cases empty
  · exact SevenHeavy.C1898.excluded (covers1898 h1834) free back left right
  · exact SevenHeavy.C1900.excluded (covers1900 h1644) free back left right
  · obtain ⟨_, empty, _⟩ := covers2231 h2103 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2267 h219 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2279 h2277 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2285 h2277 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2363 h2331 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2395 h2331 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2411 h2403 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2419 h2403 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2455 h2451 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2459 h2457 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2461 h2457 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2483 h2451 free back left
    cases empty
  · exact SevenHeavy.C2489.excluded (covers2489 h2457) free back left right
  · exact SevenHeavy.C2503.excluded (covers2503 h2439) free back left right
  · obtain ⟨_, empty, _⟩ := covers2507 h2505 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2509 h461 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2510 h2506 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2515 h2451 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2521 h2457 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2522 h2506 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2615 h2103 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2619 h571 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2663 h2631 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2670 h2638 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2675 h2643 free back left
    cases empty
  · exact SevenHeavy.C2678.excluded (covers2678 h2674) free back left right
  · obtain ⟨_, empty, _⟩ := covers2711 h2710 free back left
    cases empty
  · exact SevenHeavy.C2715.excluded (covers2715 h2587) free back left right
  · obtain ⟨_, empty, _⟩ := covers2717 h2701 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2759 h2631 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2766 h2638 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2771 h2643 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2774 h2710 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2778 h2650 free back left
    cases empty
  · exact SevenHeavy.C2780.excluded (covers2780 h2764) free back left right
  · obtain ⟨_, empty, _⟩ := covers2839 h791 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2843 h795 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2845 h797 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2859 h2858 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2867 h819 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2873 h2865 free back left
    cases empty
  · exact SevenHeavy.C2874.excluded (covers2874 h2858) free back left right
  · obtain ⟨_, empty, _⟩ := covers2887 h2631 free back left
    cases empty
  · exact SevenHeavy.C2894.excluded (covers2894 h2638) free back left right
  · exact SevenHeavy.C2899.excluded (covers2899 h2643) free back left right
  · obtain ⟨_, empty, _⟩ := covers2906 h2650 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2915 h2403 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2922 h2858 free back left
    cases empty
  · exact SevenHeavy.C2929.excluded (covers2929 h2865) free back left right
  · exact SevenHeavy.C2930.excluded (covers2930 h2674) free back left right
  · obtain ⟨_, empty, _⟩ := covers2951 h2439 free back left
    cases empty
  · exact SevenHeavy.C2955.excluded (covers2955 h2443) free back left right
  · obtain ⟨_, empty, _⟩ := covers2957 h2701 free back left
    cases empty
  · exact SevenHeavy.C2958.excluded (covers2958 h2702) free back left right
  · obtain ⟨_, empty, _⟩ := covers2963 h2451 free back left
    cases empty
  · exact SevenHeavy.C2965.excluded (covers2965 h917) free back left right
  · exact SevenHeavy.C2966.excluded (covers2966 h2710) free back left right
  · obtain ⟨_, empty, _⟩ := covers2969 h2457 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers2970 h2968 free back left
    cases empty
  · exact SevenHeavy.C2972.excluded (covers2972 h2968) free back left right
  · obtain ⟨_, empty, _⟩ := covers3127 h2103 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3131 h3130 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3163 h3155 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3175 h3174 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3179 h3178 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3181 h1133 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3182 h3178 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3187 h3155 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3190 h3174 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3229 h1181 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3239 h1191 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3245 h3241 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3253 h1205 free back left
    cases empty
  · exact SevenHeavy.C3257.excluded (covers3257 h3241) free back left right
  · obtain ⟨_, empty, _⟩ := covers3271 h3267 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3275 h3267 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3277 h3276 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3278 h3276 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3289 h2265 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3292 h3276 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3299 h3267 free back left
    cases empty
  · exact SevenHeavy.C3301.excluded (covers3301 h2277) free back left right
  · obtain ⟨_, empty, _⟩ := covers3302 h3270 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3305 h3241 free back left
    cases empty
  · exact SevenHeavy.C3308.excluded (covers3308 h3276) free back left right
  · obtain ⟨_, empty, _⟩ := covers3351 h3349 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3355 h2331 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3357 h3349 free back left
    cases empty
  · exact SevenHeavy.C3371.excluded (covers3371 h3363) free back left right
  · obtain ⟨_, empty, _⟩ := covers3379 h3363 free back left
    cases empty
  · exact SevenHeavy.C3385.excluded (covers3385 h1337) free back left right
  · exact SevenHeavy.C3386.excluded (covers3386 h3130) free back left right
  · obtain ⟨_, empty, _⟩ := covers3399 h1351 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3403 h1355 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3405 h3397 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3406 h1358 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3427 h2403 free back left
    cases empty
  · exact SevenHeavy.C3433.excluded (covers3433 h1385) free back left right
  · exact SevenHeavy.C3434.excluded (covers3434 h3178) free back left right
  · exact SevenHeavy.C3463.excluded (covers3463 h2439) free back left right
  · obtain ⟨_, empty, _⟩ := covers3467 h3211 free back left
    cases empty
  · exact SevenHeavy.C3469.excluded (covers3469 h3468) free back left right
  · exact SevenHeavy.C3470.excluded (covers3470 h3468) free back left right
  · exact SevenHeavy.C3477.excluded (covers3477 h3349) free back left right
  · obtain ⟨_, empty, _⟩ := covers3481 h2457 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3484 h3468 free back left
    cases empty
  · exact SevenHeavy.C3491.excluded (covers3491 h3363) free back left right
  · obtain ⟨_, empty, _⟩ := covers3497 h3241 free back left
    cases empty
  · exact SevenHeavy.C3505.excluded (covers3505 h1457) free back left right
  · exact SevenHeavy.C3512.excluded (covers3512 h3480) free back left right
  · exact SevenHeavy.C3523.excluded (covers3523 h3267) free back left right
  · exact SevenHeavy.C3525.excluded (covers3525 h3397) free back left right
  · exact SevenHeavy.C3526.excluded (covers3526 h3270) free back left right
  · exact SevenHeavy.C3529.excluded (covers3529 h2505) free back left right
  · exact SevenHeavy.C3530.excluded (covers3530 h3274) free back left right
  · obtain ⟨_, empty, _⟩ := covers3532 h3276 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3607 h3591 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3611 h2587 free back left
    cases empty
  · exact SevenHeavy.C3613.excluded (covers3613 h2589) free back left right
  · obtain ⟨_, empty, _⟩ := covers3623 h3591 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3627 h3626 free back left
    cases empty
  · exact SevenHeavy.C3629.excluded (covers3629 h3621) free back left right
  · obtain ⟨_, empty, _⟩ := covers3630 h3626 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3635 h3633 free back left
    cases empty
  · exact SevenHeavy.C3637.excluded (covers3637 h3621) free back left right
  · exact SevenHeavy.C3638.excluded (covers3638 h1590) free back left right
  · exact SevenHeavy.C3641.excluded (covers3641 h3633) free back left right
  · obtain ⟨_, empty, _⟩ := covers3642 h3626 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3655 h2631 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3662 h2638 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3667 h3155 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3670 h3668 free back left
    cases empty
  · exact SevenHeavy.C3674.excluded (covers3674 h2650) free back left right
  · exact SevenHeavy.C3676.excluded (covers3676 h3668) free back left right
  · obtain ⟨_, empty, _⟩ := covers3683 h1635 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3685 h3621 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3686 h1638 free back left
    cases empty
  · obtain ⟨_, empty, _⟩ := covers3690 h3178 free back left
    cases empty
  · exact SevenHeavy.C3692.excluded (covers3692 h1644) free back left right
  · exact SevenHeavy.C3697.excluded (covers3697 h3633) free back left right
  · exact SevenHeavy.C3698.excluded (covers3698 h2674) free back left right
  · exact SevenHeavy.C3700.excluded (covers3700 h3668) free back left right
  · obtain ⟨_, empty, _⟩ := covers3719 h3591 free back left
    cases empty
  · exact SevenHeavy.C3723.excluded (covers3723 h3211) free back left right
  · obtain ⟨_, empty, _⟩ := covers3725 h2701 free back left
    cases empty
  · exact SevenHeavy.C3726.excluded (covers3726 h2702) free back left right
  · exact SevenHeavy.C3733.excluded (covers3733 h3729) free back left right
  · obtain ⟨_, empty, _⟩ := covers3737 h3736 free back left
    cases empty
  · exact SevenHeavy.C3740.excluded (covers3740 h3736) free back left right
  · obtain ⟨_, empty, _⟩ := covers3779 h3267 free back left
    cases empty
  · exact SevenHeavy.C3781.excluded (covers3781 h1733) free back left right
  · exact SevenHeavy.C3782.excluded (covers3782 h3270) free back left right
  · exact SevenHeavy.C3786.excluded (covers3786 h3274) free back left right
  · obtain ⟨_, empty, _⟩ := covers3788 h3276 free back left
    cases empty
  · exact SevenHeavy.C3793.excluded (covers3793 h3729) free back left right
  · exact SevenHeavy.C3796.excluded (covers3796 h3668) free back left right
  · exact SevenHeavy.C3800.excluded (covers3800 h3736) free back left right

#print axioms exclude_of_sources
end Erdos142Interval90.SevenProjection
