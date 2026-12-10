import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet170 : List String := ["T9Vxh?gLgk$05*}M;XM3FAP$cgh]9rb.","6mlR&ERk#1(F%}AvXhOkA<3z~%J5j{}n",">w{@W<=*}/nz_A>Khw_-*IiN)N-th41s","+gIC?9o<+#XT{^]>1Xt1A8&Hnb,07kHW","l1S@$_['/73F0aA4zR'q2k0ZQ.@8CE_a","ni?0*3@jLXRUdN>ylwa$xT.)emASNhvQ","{MRX%r5r^V4I<?7&i|[e]t`E([@2o/%j","@efQ^4z'#c<oVkP=~*0b?'rk0}b9*Bkd","E(*o?0c2>,*Tj(4dDSiIa-y+P`%+HT)*","'35?e1-JdWMvf@ugqL];uM;5&`Wgb'A'","Q5'/XxQL)&O?bH{o_pRss#>*q9(bt.;3","^:1#8TTi`WgHLo#U]K.n3]q1uJ~`S2=t",".RxF^^.^+B-_+?,#"]

theorem fallback170 : Refuted 170 :=
  certified 170 [2,212,395,551,683,792,882,955,1010,1052,1083,1102,1115,1121] packet170 (by decide +kernel) (by decide +kernel)
#print axioms fallback170
end E107Copy91
