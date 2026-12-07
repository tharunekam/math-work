import DenseRightPage0000
import DenseRightPage0032
import DenseRightPage0064
import DenseRightPage0096
import DenseRightPage0128
import DenseRightPage0160
import DenseRightPage0192
import DenseRightPage0224
import DenseRightPage0256
import DenseRightPage0288
import DenseRightPage0320
import DenseRightPage0352
import DenseRightPage0384
import DenseRightPage0416
import DenseRightPage0448
import DenseRightPage0480
import DenseRightPage0512
import DenseRightPage0544
import DenseRightPage0576
import DenseRightPage0608
import DenseRightPage0640
import DenseRightPage0672
import DenseRightPage0704
import DenseRightPage0736
import DenseRightPage0768
import DenseRightPage0800
import DenseRightPage0832
import DenseRightPage0864
import DenseRightPage0896
import DenseRightPage0928
import DenseRightPage0960
import DenseRightPage0992
import DenseRightPage1024
import DenseRightPage1056
import DenseRightPage1088
import DenseRightPage1120
import DenseRightPage1152
import DenseRightPage1184
import DenseRightPage1216
import DenseRightPage1248
import DenseRightPage1280
import DenseRightPage1312
import DenseRightPage1344
import DenseRightPage1376
import DenseRightPage1408
import DenseRightPage1440
import DenseRightPage1472
import DenseRightPage1504
import DenseRightPage1536
import DenseRightPage1568
import DenseRightPage1600
import DenseRightPage1632
import DenseRightPage1664
import DenseRightPage1696
import DenseRightPage1728
import DenseRightPage1760
import DenseRightPage1792
import DenseRightPage1824
import DenseRightPage1856
import DenseRightPage1888
import DenseRightPage1920
import DenseRightPage1952
import DenseRightPage1984
import DenseRightPage2016
import DenseRightPage2048
import DenseRightPage2080
import DenseRightPage2112
import DenseRightPage2144
import DenseRightPage2176
import DenseRightPage2208
import DenseRightPage2240
import DenseRightPage2272
import DenseRightPage2304
import DenseRightPage2336
import DenseRightPage2368
import DenseRightPage2400
import DenseRightPage2432
import DenseRightPage2464
import DenseRightPage2496
import DenseRightPage2528
import DenseRightPage2560
import DenseRightPage2592
import DenseRightPage2624
import DenseRightPage2656
import DenseRightPage2688
import DenseRightPage2720
import DenseRightPage2752
import DenseRightPage2784
import DenseRightPage2816
import DenseRightPage2848
import DenseRightPage2880

namespace Erdos142Interval90.DenseRightSpectrum.Checked
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped
open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.DensePopulation
open Erdos142Interval90.DenseRightSpectrum
set_option maxRecDepth 131072
set_option maxHeartbeats 0

def entries : List Entry := ((((((page0000 ++ page0032) ++ (page0064 ++ (page0096 ++ page0128))) ++ ((page0160 ++ (page0192 ++ page0224)) ++ (page0256 ++ (page0288 ++ page0320)))) ++ (((page0352 ++ page0384) ++ (page0416 ++ (page0448 ++ page0480))) ++ ((page0512 ++ (page0544 ++ page0576)) ++ (page0608 ++ (page0640 ++ page0672))))) ++ ((((page0704 ++ page0736) ++ (page0768 ++ (page0800 ++ page0832))) ++ ((page0864 ++ (page0896 ++ page0928)) ++ (page0960 ++ (page0992 ++ page1024)))) ++ (((page1056 ++ (page1088 ++ page1120)) ++ (page1152 ++ (page1184 ++ page1216))) ++ ((page1248 ++ (page1280 ++ page1312)) ++ (page1344 ++ (page1376 ++ page1408)))))) ++ (((((page1440 ++ page1472) ++ (page1504 ++ (page1536 ++ page1568))) ++ ((page1600 ++ (page1632 ++ page1664)) ++ (page1696 ++ (page1728 ++ page1760)))) ++ (((page1792 ++ (page1824 ++ page1856)) ++ (page1888 ++ (page1920 ++ page1952))) ++ ((page1984 ++ (page2016 ++ page2048)) ++ (page2080 ++ (page2112 ++ page2144))))) ++ ((((page2176 ++ page2208) ++ (page2240 ++ (page2272 ++ page2304))) ++ ((page2336 ++ (page2368 ++ page2400)) ++ (page2432 ++ (page2464 ++ page2496)))) ++ (((page2528 ++ (page2560 ++ page2592)) ++ (page2624 ++ (page2656 ++ page2688))) ++ ((page2720 ++ (page2752 ++ page2784)) ++ (page2816 ++ (page2848 ++ page2880)))))))
theorem exact_entries : Accurate entries := (combine (combine (combine (combine (combine (combine page0000Exact page0032Exact) (combine page0064Exact (combine page0096Exact page0128Exact))) (combine (combine page0160Exact (combine page0192Exact page0224Exact)) (combine page0256Exact (combine page0288Exact page0320Exact)))) (combine (combine (combine page0352Exact page0384Exact) (combine page0416Exact (combine page0448Exact page0480Exact))) (combine (combine page0512Exact (combine page0544Exact page0576Exact)) (combine page0608Exact (combine page0640Exact page0672Exact))))) (combine (combine (combine (combine page0704Exact page0736Exact) (combine page0768Exact (combine page0800Exact page0832Exact))) (combine (combine page0864Exact (combine page0896Exact page0928Exact)) (combine page0960Exact (combine page0992Exact page1024Exact)))) (combine (combine (combine page1056Exact (combine page1088Exact page1120Exact)) (combine page1152Exact (combine page1184Exact page1216Exact))) (combine (combine page1248Exact (combine page1280Exact page1312Exact)) (combine page1344Exact (combine page1376Exact page1408Exact)))))) (combine (combine (combine (combine (combine page1440Exact page1472Exact) (combine page1504Exact (combine page1536Exact page1568Exact))) (combine (combine page1600Exact (combine page1632Exact page1664Exact)) (combine page1696Exact (combine page1728Exact page1760Exact)))) (combine (combine (combine page1792Exact (combine page1824Exact page1856Exact)) (combine page1888Exact (combine page1920Exact page1952Exact))) (combine (combine page1984Exact (combine page2016Exact page2048Exact)) (combine page2080Exact (combine page2112Exact page2144Exact))))) (combine (combine (combine (combine page2176Exact page2208Exact) (combine page2240Exact (combine page2272Exact page2304Exact))) (combine (combine page2336Exact (combine page2368Exact page2400Exact)) (combine page2432Exact (combine page2464Exact page2496Exact)))) (combine (combine (combine page2528Exact (combine page2560Exact page2592Exact)) (combine page2624Exact (combine page2656Exact page2688Exact))) (combine (combine page2720Exact (combine page2752Exact page2784Exact)) (combine page2816Exact (combine page2848Exact page2880Exact)))))))

#print axioms exact_entries
end Erdos142Interval90.DenseRightSpectrum.Checked
