import Bound0000000
import Bound0000096
import Bound0000192
import Bound0000288
import Bound0000384
import Bound0000480
import Bound0000576
import Bound0000672
import Bound0000768
import Bound0000864
import Bound0000960
import Bound0001056
import Bound0001152
import Bound0001248
import Bound0001344
import Bound0001440
import Bound0001536
import Bound0001632
import Bound0001728
import Bound0001824
import Bound0001920
import Bound0002016
import Bound0002112
import Bound0002208
import Bound0002304
import Bound0002400
import Bound0002496
import Bound0002592
import Bound0002688
import Bound0002784
import Bound0002880
import Bound0002976
import Bound0003072
import Bound0003168
import Bound0003264
import Bound0003360
import Bound0003456
import Bound0003552
import Bound0003648
import Bound0003744
import Bound0003840
import Bound0003936
import Bound0004032
import Bound0004128
import Bound0004224
import Bound0004320
import Bound0004416
import Bound0004512
import Bound0004608
import Bound0004704
import Bound0004800
import Bound0004896
import Bound0004992
import Bound0005088
import Bound0005184
import Bound0005280
import Bound0005376
import Bound0005472
import Bound0005568
import Bound0005664
import Bound0005760
import Bound0005856
import Bound0005952
import Bound0006048
import Bound0006144
import Bound0006240
import Bound0006336
import Bound0006432
import Bound0006528
import Bound0006624
import Bound0006720
import Bound0006816
import Bound0006912
import Bound0007008
import Bound0007104
import Bound0007200
import Bound0007296
import Bound0007392
import Bound0007488
import Bound0007584
import Bound0007680
import Bound0007776
import Bound0007872
import Bound0007968
import Bound0008064
import Bound0008160
import Bound0008256
import Bound0008352
import Bound0008448
import Bound0008544
import Bound0008640
import Bound0008736
import Bound0008832
import Bound0008928
import Bound0009024
import Bound0009120
import Bound0009216
import Bound0009312
import Bound0009408
import Bound0009504
import Bound0009600
import Bound0009696
import Bound0009792
import Bound0009888
import Bound0009984
import Bound0010080
import Bound0010176
import Bound0010272
import Bound0010368
import Bound0010464
import Bound0010560
import Bound0010656
import Bound0010752
import Bound0010848
import Bound0010944
import Bound0011040
import Bound0011136
import Bound0011232
import Bound0011328
import Bound0011424
import Bound0011520
import Bound0011616
import Bound0011712
import Bound0011808
import Bound0011904

namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem verified_blocks (b : Fin 125) (j : Fin 96)
    (hm : (96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0000000 j hm
  · exact block0000096 j hm
  · exact block0000192 j hm
  · exact block0000288 j hm
  · exact block0000384 j hm
  · exact block0000480 j hm
  · exact block0000576 j hm
  · exact block0000672 j hm
  · exact block0000768 j hm
  · exact block0000864 j hm
  · exact block0000960 j hm
  · exact block0001056 j hm
  · exact block0001152 j hm
  · exact block0001248 j hm
  · exact block0001344 j hm
  · exact block0001440 j hm
  · exact block0001536 j hm
  · exact block0001632 j hm
  · exact block0001728 j hm
  · exact block0001824 j hm
  · exact block0001920 j hm
  · exact block0002016 j hm
  · exact block0002112 j hm
  · exact block0002208 j hm
  · exact block0002304 j hm
  · exact block0002400 j hm
  · exact block0002496 j hm
  · exact block0002592 j hm
  · exact block0002688 j hm
  · exact block0002784 j hm
  · exact block0002880 j hm
  · exact block0002976 j hm
  · exact block0003072 j hm
  · exact block0003168 j hm
  · exact block0003264 j hm
  · exact block0003360 j hm
  · exact block0003456 j hm
  · exact block0003552 j hm
  · exact block0003648 j hm
  · exact block0003744 j hm
  · exact block0003840 j hm
  · exact block0003936 j hm
  · exact block0004032 j hm
  · exact block0004128 j hm
  · exact block0004224 j hm
  · exact block0004320 j hm
  · exact block0004416 j hm
  · exact block0004512 j hm
  · exact block0004608 j hm
  · exact block0004704 j hm
  · exact block0004800 j hm
  · exact block0004896 j hm
  · exact block0004992 j hm
  · exact block0005088 j hm
  · exact block0005184 j hm
  · exact block0005280 j hm
  · exact block0005376 j hm
  · exact block0005472 j hm
  · exact block0005568 j hm
  · exact block0005664 j hm
  · exact block0005760 j hm
  · exact block0005856 j hm
  · exact block0005952 j hm
  · exact block0006048 j hm
  · exact block0006144 j hm
  · exact block0006240 j hm
  · exact block0006336 j hm
  · exact block0006432 j hm
  · exact block0006528 j hm
  · exact block0006624 j hm
  · exact block0006720 j hm
  · exact block0006816 j hm
  · exact block0006912 j hm
  · exact block0007008 j hm
  · exact block0007104 j hm
  · exact block0007200 j hm
  · exact block0007296 j hm
  · exact block0007392 j hm
  · exact block0007488 j hm
  · exact block0007584 j hm
  · exact block0007680 j hm
  · exact block0007776 j hm
  · exact block0007872 j hm
  · exact block0007968 j hm
  · exact block0008064 j hm
  · exact block0008160 j hm
  · exact block0008256 j hm
  · exact block0008352 j hm
  · exact block0008448 j hm
  · exact block0008544 j hm
  · exact block0008640 j hm
  · exact block0008736 j hm
  · exact block0008832 j hm
  · exact block0008928 j hm
  · exact block0009024 j hm
  · exact block0009120 j hm
  · exact block0009216 j hm
  · exact block0009312 j hm
  · exact block0009408 j hm
  · exact block0009504 j hm
  · exact block0009600 j hm
  · exact block0009696 j hm
  · exact block0009792 j hm
  · exact block0009888 j hm
  · exact block0009984 j hm
  · exact block0010080 j hm
  · exact block0010176 j hm
  · exact block0010272 j hm
  · exact block0010368 j hm
  · exact block0010464 j hm
  · exact block0010560 j hm
  · exact block0010656 j hm
  · exact block0010752 j hm
  · exact block0010848 j hm
  · exact block0010944 j hm
  · exact block0011040 j hm
  · exact block0011136 j hm
  · exact block0011232 j hm
  · exact block0011328 j hm
  · exact block0011424 j hm
  · exact block0011520 j hm
  · exact block0011616 j hm
  · exact block0011712 j hm
  · exact block0011808 j hm
  · exact block0011904 j hm
theorem multiplier_gt_12000 (m : ℕ) (hm : m.Coprime 6)
    (h : ∀ k l : ℕ, ¬ (2^k*3^l*m+1).Prime) : 12000 < m := by
  by_contra! low
  by_cases edge : m=12000
  · subst m; exact (by decide : ¬ Nat.Coprime 12000 6) hm
  let b : Fin 125 := ⟨m/96, by omega⟩
  let j : Fin 96 := ⟨m%96,Nat.mod_lt _ (by decide)⟩
  have eq : 96*b.val+j.val=m := by dsimp [b,j]; omega
  obtain ⟨k,l,prime⟩ := verified_blocks b j (eq ▸ hm)
  exact h k l (by simpa only [eq] using prime)
end Erdos203Work.SmallBound
