import EnvelopeOrders100
import EnvelopeOrders112
import EnvelopeOrders124
import EnvelopeOrders136
import EnvelopeOrders148
import EnvelopeOrders160
import EnvelopeOrders172
import EnvelopeOrders184
import EnvelopeOrders196
import EnvelopeOrders208
import EnvelopeOrders220
import EnvelopeOrders232
import EnvelopeOrders244
import EnvelopeOrders256
import EnvelopeOrders268
import EnvelopeOrders280
import EnvelopeOrders292
import EnvelopeOrders304
import EnvelopeOrders316
import EnvelopeOrders328
import EnvelopeOrders340
import EnvelopeOrders352
import EnvelopeOrders364
import EnvelopeOrders376
import EnvelopeOrders388
import EnvelopeOrders400
import EnvelopeOrders412
import EnvelopeOrders424
import EnvelopeOrders436
import EnvelopeOrders448
import EnvelopeOrders460
import EnvelopeOrders472
import EnvelopeOrders484
import EnvelopeOrders496
import EnvelopeOrders508
import EnvelopeOrders520
import EnvelopeOrders532
import EnvelopeOrders544
import EnvelopeOrders556
import EnvelopeOrders568
import EnvelopeOrders580
import EnvelopeOrders592
import EnvelopeOrders604
import EnvelopeOrders616
import EnvelopeOrders628
import EnvelopeOrders640
import EnvelopeOrders652
import EnvelopeOrders664
import EnvelopeOrders676
import EnvelopeOrders688
import EnvelopeOrders700
import EnvelopeOrders712
import EnvelopeOrders724
import EnvelopeOrders736
import EnvelopeOrders748
import EnvelopeOrders760
import EnvelopeOrders772
import EnvelopeOrders784
import EnvelopeOrders796
import EnvelopeOrders808
import EnvelopeOrders820
import EnvelopeOrders832
import EnvelopeOrders844
import EnvelopeOrders856
import EnvelopeOrders868
import EnvelopeOrders880
import EnvelopeOrders892
import EnvelopeOrders904
import EnvelopeOrders916
import EnvelopeOrders928
import EnvelopeOrders940
import EnvelopeOrders952
import EnvelopeOrders964
import EnvelopeOrders976
import EnvelopeOrders988
import EnvelopeOrders1000
import EnvelopeOrders1012
import EnvelopeOrders1024
import FormalConjectures.ErdosProblems.«30»

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxHeartbeats 4000000

theorem all_orders (m : ℕ) (hl : 100 ≤ m) (hh : m ≤ 1029) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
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

theorem four_above_sqrt (N : ℕ) (hl : 9216 ≤ N) (hu : N < 1052676) :
    N.sqrt + 4 ≤ Erdos30.h N := by
  refine interval_of_orders (lo := 100) (hi := 1029) (gain := 4) (by decide) ?_ N hl hu
  intro m hm hn
  apply (all_orders m hm hn).trans
  apply capacity_mono
  apply Nat.pow_le_pow_left
  unfold gainAt
  split <;> omega

theorem five_above_except (N : ℕ) (hl : 9025 ≤ N) (hu : N < 1050625)
    (allowed : N.sqrt + 5 ∉ exceptions) : N.sqrt + 5 ≤ Erdos30.h N := by
  have lb : 95 ≤ N.sqrt := Nat.le_sqrt'.2 hl
  have ub : N.sqrt < 1025 := Nat.sqrt_lt'.2 hu
  have fit := all_orders (N.sqrt + 5) (by omega) (by omega)
  rw [gainAt, if_neg allowed, Nat.add_sub_cancel] at fit
  exact fit.trans (capacity_mono (Nat.sqrt_le' N))

theorem five_above_sqrt (N : ℕ) (hl : 43681 ≤ N) (hu : N < 1050625) :
    N.sqrt + 5 ≤ Erdos30.h N := by
  have lb : 209 ≤ N.sqrt := Nat.le_sqrt'.2 hl
  apply five_above_except N (by omega) hu
  simp [exceptions] <;> omega

end W866.RulerEnvelope

#print axioms W866.RulerEnvelope.four_above_sqrt
#print axioms W866.RulerEnvelope.five_above_except
#print axioms W866.RulerEnvelope.five_above_sqrt
