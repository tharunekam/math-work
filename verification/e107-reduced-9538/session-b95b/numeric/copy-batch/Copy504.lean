import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet504 : List String := ["T9,w{EOn&EhQz.#//uFH.I&M3Lm<-/l`","$KZ^e^xplc$7#)^LAI:pcH@tvUg$:2%t","hF##[2'@x1l@T_l?)]i:oQJ}%zHpXG:k","m@2ph;6tk+'3*3Mc](j(@G~fGNNt/:R5","w[KG],<-744q)hX:^q{KzQ9kMW.EM,kR","&,62''~*YK?,}H(ByJPvFWW&S8KqN,$y","X]]GH5s_D[1]j@yFRpW4*3-;q>-v^@AD",":?NrWJu4j/V?WsV7Q8-q3d2IFdE&b+@A","h*Np%h*DOq*;qu?`'b*#"]

theorem fallback504 : Refuted 504 :=
  certified 504 [3,213,395,550,683,792,882,955,1010,1052,1083,1102,1114,1121] packet504 (by decide +kernel) (by decide +kernel)
#print axioms fallback504
end E107Copy91
