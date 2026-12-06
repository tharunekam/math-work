import FourSixChunk0
import FourSixChunk1
import FourSixChunk2
import FourSixChunk3
import FourSixChunk4
import FourSixChunk5
import FourSixChunk6
import FourSixChunk7

namespace EricksonFamily.FourSix

private theorem below {k : Nat} (hk : k<3404) : (∃ n, Layout n k) ↔ k∉gaps := by
  by_cases below0 : k<64
  · have pos : k-0<band0.orders.size := by change k-0<64; omega
    have eq : band0.start+(k-0)=k := by change 0+(k-0)=k; omega
    simpa only [eq] using classification_at band0 pos (by simpa only [eq] using hk)
  by_cases below1 : k<128
  · have pos : k-64<band64.orders.size := by change k-64<64; omega
    have eq : band64.start+(k-64)=k := by change 64+(k-64)=k; omega
    simpa only [eq] using classification_at band64 pos (by simpa only [eq] using hk)
  by_cases below2 : k<192
  · have pos : k-128<band128.orders.size := by change k-128<64; omega
    have eq : band128.start+(k-128)=k := by change 128+(k-128)=k; omega
    simpa only [eq] using classification_at band128 pos (by simpa only [eq] using hk)
  by_cases below3 : k<256
  · have pos : k-192<band192.orders.size := by change k-192<64; omega
    have eq : band192.start+(k-192)=k := by change 192+(k-192)=k; omega
    simpa only [eq] using classification_at band192 pos (by simpa only [eq] using hk)
  by_cases below4 : k<320
  · have pos : k-256<band256.orders.size := by change k-256<64; omega
    have eq : band256.start+(k-256)=k := by change 256+(k-256)=k; omega
    simpa only [eq] using classification_at band256 pos (by simpa only [eq] using hk)
  by_cases below5 : k<384
  · have pos : k-320<band320.orders.size := by change k-320<64; omega
    have eq : band320.start+(k-320)=k := by change 320+(k-320)=k; omega
    simpa only [eq] using classification_at band320 pos (by simpa only [eq] using hk)
  by_cases below6 : k<448
  · have pos : k-384<band384.orders.size := by change k-384<64; omega
    have eq : band384.start+(k-384)=k := by change 384+(k-384)=k; omega
    simpa only [eq] using classification_at band384 pos (by simpa only [eq] using hk)
  by_cases below7 : k<512
  · have pos : k-448<band448.orders.size := by change k-448<64; omega
    have eq : band448.start+(k-448)=k := by change 448+(k-448)=k; omega
    simpa only [eq] using classification_at band448 pos (by simpa only [eq] using hk)
  by_cases below8 : k<576
  · have pos : k-512<band512.orders.size := by change k-512<64; omega
    have eq : band512.start+(k-512)=k := by change 512+(k-512)=k; omega
    simpa only [eq] using classification_at band512 pos (by simpa only [eq] using hk)
  by_cases below9 : k<640
  · have pos : k-576<band576.orders.size := by change k-576<64; omega
    have eq : band576.start+(k-576)=k := by change 576+(k-576)=k; omega
    simpa only [eq] using classification_at band576 pos (by simpa only [eq] using hk)
  by_cases below10 : k<704
  · have pos : k-640<band640.orders.size := by change k-640<64; omega
    have eq : band640.start+(k-640)=k := by change 640+(k-640)=k; omega
    simpa only [eq] using classification_at band640 pos (by simpa only [eq] using hk)
  by_cases below11 : k<768
  · have pos : k-704<band704.orders.size := by change k-704<64; omega
    have eq : band704.start+(k-704)=k := by change 704+(k-704)=k; omega
    simpa only [eq] using classification_at band704 pos (by simpa only [eq] using hk)
  by_cases below12 : k<832
  · have pos : k-768<band768.orders.size := by change k-768<64; omega
    have eq : band768.start+(k-768)=k := by change 768+(k-768)=k; omega
    simpa only [eq] using classification_at band768 pos (by simpa only [eq] using hk)
  by_cases below13 : k<896
  · have pos : k-832<band832.orders.size := by change k-832<64; omega
    have eq : band832.start+(k-832)=k := by change 832+(k-832)=k; omega
    simpa only [eq] using classification_at band832 pos (by simpa only [eq] using hk)
  by_cases below14 : k<960
  · have pos : k-896<band896.orders.size := by change k-896<64; omega
    have eq : band896.start+(k-896)=k := by change 896+(k-896)=k; omega
    simpa only [eq] using classification_at band896 pos (by simpa only [eq] using hk)
  by_cases below15 : k<1024
  · have pos : k-960<band960.orders.size := by change k-960<64; omega
    have eq : band960.start+(k-960)=k := by change 960+(k-960)=k; omega
    simpa only [eq] using classification_at band960 pos (by simpa only [eq] using hk)
  by_cases below16 : k<1088
  · have pos : k-1024<band1024.orders.size := by change k-1024<64; omega
    have eq : band1024.start+(k-1024)=k := by change 1024+(k-1024)=k; omega
    simpa only [eq] using classification_at band1024 pos (by simpa only [eq] using hk)
  by_cases below17 : k<1152
  · have pos : k-1088<band1088.orders.size := by change k-1088<64; omega
    have eq : band1088.start+(k-1088)=k := by change 1088+(k-1088)=k; omega
    simpa only [eq] using classification_at band1088 pos (by simpa only [eq] using hk)
  by_cases below18 : k<1216
  · have pos : k-1152<band1152.orders.size := by change k-1152<64; omega
    have eq : band1152.start+(k-1152)=k := by change 1152+(k-1152)=k; omega
    simpa only [eq] using classification_at band1152 pos (by simpa only [eq] using hk)
  by_cases below19 : k<1280
  · have pos : k-1216<band1216.orders.size := by change k-1216<64; omega
    have eq : band1216.start+(k-1216)=k := by change 1216+(k-1216)=k; omega
    simpa only [eq] using classification_at band1216 pos (by simpa only [eq] using hk)
  by_cases below20 : k<1344
  · have pos : k-1280<band1280.orders.size := by change k-1280<64; omega
    have eq : band1280.start+(k-1280)=k := by change 1280+(k-1280)=k; omega
    simpa only [eq] using classification_at band1280 pos (by simpa only [eq] using hk)
  by_cases below21 : k<1408
  · have pos : k-1344<band1344.orders.size := by change k-1344<64; omega
    have eq : band1344.start+(k-1344)=k := by change 1344+(k-1344)=k; omega
    simpa only [eq] using classification_at band1344 pos (by simpa only [eq] using hk)
  by_cases below22 : k<1472
  · have pos : k-1408<band1408.orders.size := by change k-1408<64; omega
    have eq : band1408.start+(k-1408)=k := by change 1408+(k-1408)=k; omega
    simpa only [eq] using classification_at band1408 pos (by simpa only [eq] using hk)
  by_cases below23 : k<1536
  · have pos : k-1472<band1472.orders.size := by change k-1472<64; omega
    have eq : band1472.start+(k-1472)=k := by change 1472+(k-1472)=k; omega
    simpa only [eq] using classification_at band1472 pos (by simpa only [eq] using hk)
  by_cases below24 : k<1600
  · have pos : k-1536<band1536.orders.size := by change k-1536<64; omega
    have eq : band1536.start+(k-1536)=k := by change 1536+(k-1536)=k; omega
    simpa only [eq] using classification_at band1536 pos (by simpa only [eq] using hk)
  by_cases below25 : k<1664
  · have pos : k-1600<band1600.orders.size := by change k-1600<64; omega
    have eq : band1600.start+(k-1600)=k := by change 1600+(k-1600)=k; omega
    simpa only [eq] using classification_at band1600 pos (by simpa only [eq] using hk)
  by_cases below26 : k<1728
  · have pos : k-1664<band1664.orders.size := by change k-1664<64; omega
    have eq : band1664.start+(k-1664)=k := by change 1664+(k-1664)=k; omega
    simpa only [eq] using classification_at band1664 pos (by simpa only [eq] using hk)
  by_cases below27 : k<1792
  · have pos : k-1728<band1728.orders.size := by change k-1728<64; omega
    have eq : band1728.start+(k-1728)=k := by change 1728+(k-1728)=k; omega
    simpa only [eq] using classification_at band1728 pos (by simpa only [eq] using hk)
  by_cases below28 : k<1856
  · have pos : k-1792<band1792.orders.size := by change k-1792<64; omega
    have eq : band1792.start+(k-1792)=k := by change 1792+(k-1792)=k; omega
    simpa only [eq] using classification_at band1792 pos (by simpa only [eq] using hk)
  by_cases below29 : k<1920
  · have pos : k-1856<band1856.orders.size := by change k-1856<64; omega
    have eq : band1856.start+(k-1856)=k := by change 1856+(k-1856)=k; omega
    simpa only [eq] using classification_at band1856 pos (by simpa only [eq] using hk)
  by_cases below30 : k<1984
  · have pos : k-1920<band1920.orders.size := by change k-1920<64; omega
    have eq : band1920.start+(k-1920)=k := by change 1920+(k-1920)=k; omega
    simpa only [eq] using classification_at band1920 pos (by simpa only [eq] using hk)
  by_cases below31 : k<2048
  · have pos : k-1984<band1984.orders.size := by change k-1984<64; omega
    have eq : band1984.start+(k-1984)=k := by change 1984+(k-1984)=k; omega
    simpa only [eq] using classification_at band1984 pos (by simpa only [eq] using hk)
  by_cases below32 : k<2112
  · have pos : k-2048<band2048.orders.size := by change k-2048<64; omega
    have eq : band2048.start+(k-2048)=k := by change 2048+(k-2048)=k; omega
    simpa only [eq] using classification_at band2048 pos (by simpa only [eq] using hk)
  by_cases below33 : k<2176
  · have pos : k-2112<band2112.orders.size := by change k-2112<64; omega
    have eq : band2112.start+(k-2112)=k := by change 2112+(k-2112)=k; omega
    simpa only [eq] using classification_at band2112 pos (by simpa only [eq] using hk)
  by_cases below34 : k<2240
  · have pos : k-2176<band2176.orders.size := by change k-2176<64; omega
    have eq : band2176.start+(k-2176)=k := by change 2176+(k-2176)=k; omega
    simpa only [eq] using classification_at band2176 pos (by simpa only [eq] using hk)
  by_cases below35 : k<2304
  · have pos : k-2240<band2240.orders.size := by change k-2240<64; omega
    have eq : band2240.start+(k-2240)=k := by change 2240+(k-2240)=k; omega
    simpa only [eq] using classification_at band2240 pos (by simpa only [eq] using hk)
  by_cases below36 : k<2368
  · have pos : k-2304<band2304.orders.size := by change k-2304<64; omega
    have eq : band2304.start+(k-2304)=k := by change 2304+(k-2304)=k; omega
    simpa only [eq] using classification_at band2304 pos (by simpa only [eq] using hk)
  by_cases below37 : k<2432
  · have pos : k-2368<band2368.orders.size := by change k-2368<64; omega
    have eq : band2368.start+(k-2368)=k := by change 2368+(k-2368)=k; omega
    simpa only [eq] using classification_at band2368 pos (by simpa only [eq] using hk)
  by_cases below38 : k<2496
  · have pos : k-2432<band2432.orders.size := by change k-2432<64; omega
    have eq : band2432.start+(k-2432)=k := by change 2432+(k-2432)=k; omega
    simpa only [eq] using classification_at band2432 pos (by simpa only [eq] using hk)
  by_cases below39 : k<2560
  · have pos : k-2496<band2496.orders.size := by change k-2496<64; omega
    have eq : band2496.start+(k-2496)=k := by change 2496+(k-2496)=k; omega
    simpa only [eq] using classification_at band2496 pos (by simpa only [eq] using hk)
  by_cases below40 : k<2624
  · have pos : k-2560<band2560.orders.size := by change k-2560<64; omega
    have eq : band2560.start+(k-2560)=k := by change 2560+(k-2560)=k; omega
    simpa only [eq] using classification_at band2560 pos (by simpa only [eq] using hk)
  by_cases below41 : k<2688
  · have pos : k-2624<band2624.orders.size := by change k-2624<64; omega
    have eq : band2624.start+(k-2624)=k := by change 2624+(k-2624)=k; omega
    simpa only [eq] using classification_at band2624 pos (by simpa only [eq] using hk)
  by_cases below42 : k<2752
  · have pos : k-2688<band2688.orders.size := by change k-2688<64; omega
    have eq : band2688.start+(k-2688)=k := by change 2688+(k-2688)=k; omega
    simpa only [eq] using classification_at band2688 pos (by simpa only [eq] using hk)
  by_cases below43 : k<2816
  · have pos : k-2752<band2752.orders.size := by change k-2752<64; omega
    have eq : band2752.start+(k-2752)=k := by change 2752+(k-2752)=k; omega
    simpa only [eq] using classification_at band2752 pos (by simpa only [eq] using hk)
  by_cases below44 : k<2880
  · have pos : k-2816<band2816.orders.size := by change k-2816<64; omega
    have eq : band2816.start+(k-2816)=k := by change 2816+(k-2816)=k; omega
    simpa only [eq] using classification_at band2816 pos (by simpa only [eq] using hk)
  by_cases below45 : k<2944
  · have pos : k-2880<band2880.orders.size := by change k-2880<64; omega
    have eq : band2880.start+(k-2880)=k := by change 2880+(k-2880)=k; omega
    simpa only [eq] using classification_at band2880 pos (by simpa only [eq] using hk)
  by_cases below46 : k<3008
  · have pos : k-2944<band2944.orders.size := by change k-2944<64; omega
    have eq : band2944.start+(k-2944)=k := by change 2944+(k-2944)=k; omega
    simpa only [eq] using classification_at band2944 pos (by simpa only [eq] using hk)
  by_cases below47 : k<3072
  · have pos : k-3008<band3008.orders.size := by change k-3008<64; omega
    have eq : band3008.start+(k-3008)=k := by change 3008+(k-3008)=k; omega
    simpa only [eq] using classification_at band3008 pos (by simpa only [eq] using hk)
  by_cases below48 : k<3136
  · have pos : k-3072<band3072.orders.size := by change k-3072<64; omega
    have eq : band3072.start+(k-3072)=k := by change 3072+(k-3072)=k; omega
    simpa only [eq] using classification_at band3072 pos (by simpa only [eq] using hk)
  by_cases below49 : k<3200
  · have pos : k-3136<band3136.orders.size := by change k-3136<64; omega
    have eq : band3136.start+(k-3136)=k := by change 3136+(k-3136)=k; omega
    simpa only [eq] using classification_at band3136 pos (by simpa only [eq] using hk)
  by_cases below50 : k<3264
  · have pos : k-3200<band3200.orders.size := by change k-3200<64; omega
    have eq : band3200.start+(k-3200)=k := by change 3200+(k-3200)=k; omega
    simpa only [eq] using classification_at band3200 pos (by simpa only [eq] using hk)
  by_cases below51 : k<3328
  · have pos : k-3264<band3264.orders.size := by change k-3264<64; omega
    have eq : band3264.start+(k-3264)=k := by change 3264+(k-3264)=k; omega
    simpa only [eq] using classification_at band3264 pos (by simpa only [eq] using hk)
  by_cases below52 : k<3392
  · have pos : k-3328<band3328.orders.size := by change k-3328<64; omega
    have eq : band3328.start+(k-3328)=k := by change 3328+(k-3328)=k; omega
    simpa only [eq] using classification_at band3328 pos (by simpa only [eq] using hk)
  have pos : k-3392<band3392.orders.size := by change k-3392<12; omega
  have eq : band3392.start+(k-3392)=k := by change 3392+(k-3392)=k; omega
  simpa only [eq] using classification_at band3392 pos (by simpa only [eq] using hk)

private theorem bounded : gaps.all (fun k => decide (k≤3147))=true := by decide +kernel

theorem classification (k : Nat) : (∃ n, Layout n k) ↔ k∉gaps := by
  by_cases low : k<3404
  · exact below low
  · have impossible : k∉gaps := by
      intro h
      have le := of_decide_eq_true (List.all_eq_true.mp bounded k h)
      omega
    exact ⟨fun _ => impossible,fun _ => tail (by omega)⟩

theorem from_3148 {k : Nat} (high : 3148≤k) : ∃ n, Layout n k := by
  apply (classification k).mpr
  intro h
  have le := of_decide_eq_true (List.all_eq_true.mp bounded k h)
  omega

theorem sharp : ¬∃ n, Layout n 3147 := by
  intro h
  exact (classification 3147).mp h (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shifted_iff (m : Nat) : m ∈ targets ↔ ∃ j ∈ gaps, m=j+1 ∨ m=j+2 := by
  constructor
  · intro h
    have checked : (targets.all fun v => gaps.any fun j => decide (v=j+1 ∨ v=j+2)) = true := by decide +kernel
    obtain ⟨j,hj,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked m h)
    exact ⟨j,hj,of_decide_eq_true ok⟩
  · intro w
    obtain ⟨j,hj,eq⟩ := w
    have checked : (gaps.all fun z => decide (z+1 ∈ targets ∧ z+2 ∈ targets)) = true := by decide +kernel
    obtain ⟨h1,h2⟩ := of_decide_eq_true (List.all_eq_true.mp checked j hj)
    rcases eq with rfl | rfl
    · exact h1
    · exact h2

set_option maxRecDepth 8192 in
theorem counts : gaps.length=226 ∧ targets.length=432 := by decide +kernel

end EricksonFamily.FourSix
