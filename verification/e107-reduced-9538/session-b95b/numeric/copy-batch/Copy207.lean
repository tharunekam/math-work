import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet207 : List String := ["'#'4W#zoT0_n&=T3Do%IZgG2eXrJ)@5#","4p|sGtpp[5VH>0bs?[;Vkqp==kPe2Bnx","zm[.5dr@vl'UBvNnt]=:;8E&[p}A2G]T","~*1.%#vEh_H@_^x=1Xt1A817(@ZF5=GW","i1Q@L:@at/HJ:q6Bw[.DKcyB}]]P'v`E","|@RbS8C$|c+#<@),r|S_H^d6py(ikb:T","J+*]s0b,toJ%ah_K:?PMrG<`)uIG(<K2","m)LE`;:1?8gzUPHV3lcuVuX_*l0Y%N{1","F#Wx6^j41/uW+wEY[^U'[BiZWVC$@tm]","uS,zyMS1]Ao1$hS9$Of;4+sOjql6-H5B",":A-wD:k;o1XV^/pFSYq,.X`Nok:&n@v<","JX'gyND,p&?OCCs[81~8a.>.]Jws~D{1","[@@`SA+_e@oiEAi9]<d2gLQ9BYnZ@6F2","WIfuO'D&jtz*`hq9<_cV)Ep2q)98WO4;","U5y>hTIhU?nBgsUrie0bII_+o4{nhuy3","hh,6dtT)"]

theorem fallback207 : Refuted 207 :=
  certified 207 [2,212,395,550,683,792,882,955,1011,1053,1082,1102,1115,1121] packet207 (by decide +kernel) (by decide +kernel)
#print axioms fallback207
end E107Copy91
