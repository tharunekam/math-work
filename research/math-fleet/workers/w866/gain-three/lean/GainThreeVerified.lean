import GainRange100
import GainRange112
import GainRange124
import GainRange136
import GainRange148
import GainRange160
import GainRange172
import GainRange184
import GainRange196
import GainRange208
import GainRange220
import GainRange232
import GainRange244
import GainRange256
import GainRange268
import GainRange280
import GainRange292
import GainRange304
import GainRange316
import GainRange328
import GainRange340
import GainRange352
import GainRange364
import GainRange376
import GainRange388
import GainRange400
import GainRange412
import GainRange424
import GainRange436
import GainRange448
import GainRange460
import GainRange472
import GainRange484
import GainRange496
import GainRange508
import GainRange520
import GainRange532
import GainRange544
import GainRange556
import GainRange568
import GainRange580
import GainRange592
import GainRange604
import GainRange616
import GainRange628
import GainRange640
import GainRange652
import GainRange664
import GainRange676
import GainRange688
import GainRange700
import GainRange712
import GainRange724
import GainRange736
import GainRange748
import GainRange760
import GainRange772
import GainRange784
import GainRange796
import GainRange808
import GainRange820
import GainRange832
import GainRange844
import GainRange856
import GainRange868
import GainRange880
import GainRange892
import GainRange904
import GainRange916
import GainRange928
import GainRange940
import GainRange952
import GainRange964
import GainRange976
import GainRange988
import GainRange1000
import GainRange1012
import GainRange1024
import FormalConjectures.ErdosProblems.«30»

namespace W866.GainThree

open W866.SidonCrops
set_option maxHeartbeats 4000000

theorem all_orders (m : ℕ) (hl : 100 ≤ m) (hh : m ≤ 1026) :
    m ≤ capacity ((m-3)^2) := by
  by_cases h567 : m ≤ 567
  · by_cases h327 : m ≤ 327
    · by_cases h207 : m ≤ 207
      · by_cases h147 : m ≤ 147
        · by_cases h123 : m ≤ 123
          · by_cases h111 : m ≤ 111
            · exact range100 m (by omega) (by omega)
            · exact range112 m (by omega) (by omega)
          · by_cases h135 : m ≤ 135
            · exact range124 m (by omega) (by omega)
            · exact range136 m (by omega) (by omega)
        · by_cases h171 : m ≤ 171
          · by_cases h159 : m ≤ 159
            · exact range148 m (by omega) (by omega)
            · exact range160 m (by omega) (by omega)
          · by_cases h183 : m ≤ 183
            · exact range172 m (by omega) (by omega)
            · by_cases h195 : m ≤ 195
              · exact range184 m (by omega) (by omega)
              · exact range196 m (by omega) (by omega)
      · by_cases h267 : m ≤ 267
        · by_cases h231 : m ≤ 231
          · by_cases h219 : m ≤ 219
            · exact range208 m (by omega) (by omega)
            · exact range220 m (by omega) (by omega)
          · by_cases h243 : m ≤ 243
            · exact range232 m (by omega) (by omega)
            · by_cases h255 : m ≤ 255
              · exact range244 m (by omega) (by omega)
              · exact range256 m (by omega) (by omega)
        · by_cases h291 : m ≤ 291
          · by_cases h279 : m ≤ 279
            · exact range268 m (by omega) (by omega)
            · exact range280 m (by omega) (by omega)
          · by_cases h303 : m ≤ 303
            · exact range292 m (by omega) (by omega)
            · by_cases h315 : m ≤ 315
              · exact range304 m (by omega) (by omega)
              · exact range316 m (by omega) (by omega)
    · by_cases h447 : m ≤ 447
      · by_cases h387 : m ≤ 387
        · by_cases h351 : m ≤ 351
          · by_cases h339 : m ≤ 339
            · exact range328 m (by omega) (by omega)
            · exact range340 m (by omega) (by omega)
          · by_cases h363 : m ≤ 363
            · exact range352 m (by omega) (by omega)
            · by_cases h375 : m ≤ 375
              · exact range364 m (by omega) (by omega)
              · exact range376 m (by omega) (by omega)
        · by_cases h411 : m ≤ 411
          · by_cases h399 : m ≤ 399
            · exact range388 m (by omega) (by omega)
            · exact range400 m (by omega) (by omega)
          · by_cases h423 : m ≤ 423
            · exact range412 m (by omega) (by omega)
            · by_cases h435 : m ≤ 435
              · exact range424 m (by omega) (by omega)
              · exact range436 m (by omega) (by omega)
      · by_cases h507 : m ≤ 507
        · by_cases h471 : m ≤ 471
          · by_cases h459 : m ≤ 459
            · exact range448 m (by omega) (by omega)
            · exact range460 m (by omega) (by omega)
          · by_cases h483 : m ≤ 483
            · exact range472 m (by omega) (by omega)
            · by_cases h495 : m ≤ 495
              · exact range484 m (by omega) (by omega)
              · exact range496 m (by omega) (by omega)
        · by_cases h531 : m ≤ 531
          · by_cases h519 : m ≤ 519
            · exact range508 m (by omega) (by omega)
            · exact range520 m (by omega) (by omega)
          · by_cases h543 : m ≤ 543
            · exact range532 m (by omega) (by omega)
            · by_cases h555 : m ≤ 555
              · exact range544 m (by omega) (by omega)
              · exact range556 m (by omega) (by omega)
  · by_cases h795 : m ≤ 795
    · by_cases h675 : m ≤ 675
      · by_cases h615 : m ≤ 615
        · by_cases h591 : m ≤ 591
          · by_cases h579 : m ≤ 579
            · exact range568 m (by omega) (by omega)
            · exact range580 m (by omega) (by omega)
          · by_cases h603 : m ≤ 603
            · exact range592 m (by omega) (by omega)
            · exact range604 m (by omega) (by omega)
        · by_cases h639 : m ≤ 639
          · by_cases h627 : m ≤ 627
            · exact range616 m (by omega) (by omega)
            · exact range628 m (by omega) (by omega)
          · by_cases h651 : m ≤ 651
            · exact range640 m (by omega) (by omega)
            · by_cases h663 : m ≤ 663
              · exact range652 m (by omega) (by omega)
              · exact range664 m (by omega) (by omega)
      · by_cases h735 : m ≤ 735
        · by_cases h699 : m ≤ 699
          · by_cases h687 : m ≤ 687
            · exact range676 m (by omega) (by omega)
            · exact range688 m (by omega) (by omega)
          · by_cases h711 : m ≤ 711
            · exact range700 m (by omega) (by omega)
            · by_cases h723 : m ≤ 723
              · exact range712 m (by omega) (by omega)
              · exact range724 m (by omega) (by omega)
        · by_cases h759 : m ≤ 759
          · by_cases h747 : m ≤ 747
            · exact range736 m (by omega) (by omega)
            · exact range748 m (by omega) (by omega)
          · by_cases h771 : m ≤ 771
            · exact range760 m (by omega) (by omega)
            · by_cases h783 : m ≤ 783
              · exact range772 m (by omega) (by omega)
              · exact range784 m (by omega) (by omega)
    · by_cases h915 : m ≤ 915
      · by_cases h855 : m ≤ 855
        · by_cases h819 : m ≤ 819
          · by_cases h807 : m ≤ 807
            · exact range796 m (by omega) (by omega)
            · exact range808 m (by omega) (by omega)
          · by_cases h831 : m ≤ 831
            · exact range820 m (by omega) (by omega)
            · by_cases h843 : m ≤ 843
              · exact range832 m (by omega) (by omega)
              · exact range844 m (by omega) (by omega)
        · by_cases h879 : m ≤ 879
          · by_cases h867 : m ≤ 867
            · exact range856 m (by omega) (by omega)
            · exact range868 m (by omega) (by omega)
          · by_cases h891 : m ≤ 891
            · exact range880 m (by omega) (by omega)
            · by_cases h903 : m ≤ 903
              · exact range892 m (by omega) (by omega)
              · exact range904 m (by omega) (by omega)
      · by_cases h975 : m ≤ 975
        · by_cases h939 : m ≤ 939
          · by_cases h927 : m ≤ 927
            · exact range916 m (by omega) (by omega)
            · exact range928 m (by omega) (by omega)
          · by_cases h951 : m ≤ 951
            · exact range940 m (by omega) (by omega)
            · by_cases h963 : m ≤ 963
              · exact range952 m (by omega) (by omega)
              · exact range964 m (by omega) (by omega)
        · by_cases h999 : m ≤ 999
          · by_cases h987 : m ≤ 987
            · exact range976 m (by omega) (by omega)
            · exact range988 m (by omega) (by omega)
          · by_cases h1011 : m ≤ 1011
            · exact range1000 m (by omega) (by omega)
            · by_cases h1023 : m ≤ 1023
              · exact range1012 m (by omega) (by omega)
              · exact range1024 m (by omega) (by omega)

theorem three_above_sqrt (N : ℕ) (hl : 9409 ≤ N) (hu : N ≤ 1048575) :
    N.sqrt + 3 ≤ Erdos30.h N :=
  interval_of_orders all_orders N hl hu

end W866.GainThree

#print axioms W866.GainThree.three_above_sqrt
