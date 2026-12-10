import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet174 : List String := ["Vg.pk(vDV9$VO.)L9tCWE)6n-D#4o8nr","3cfoXIaYD/R8s(v3([(uI#cbi]9;rDIz","xP(U6U8#.K)d(#uH|G|s{63i<:,FKGuq","xcSF?`=tuHdoR,)$WGX8%LIp?K.^8kJW","n1[@4_+?$[60Yd.v@GfMB}m(IT:E5Rf0","{p(Z+02uRH~u(:LC1k+9Vx/hz#V)(]6U","VI(q)d_Al4g]G}1E-kzQR13bx'r{5Ih:","C}_2nC*'$tzi{p'-/7Do&aw17:T+5@pu","0hHn(%hG|l6V;%5#dd3JXUE^)VZL`+^K","])_2.09=H-'qLT{5)7g]|aP%qM/V?2$e",":U2#>+/|wso:>o2DTS'HP+N#~%wlA7%J","&(IO/xpn`_3?;f#R#K)6#%Q<x28/$JgJ","oj,d&]+k`^I./;a*:2#X&V{)|14htQ9,","1VG5=1iJ^,<6TI1ENlj0)55IHntD/##S","`q~5"]

theorem fallback174 : Refuted 174 :=
  certified 174 [3,213,395,550,683,792,882,955,1010,1052,1083,1102,1115,1121] packet174 (by decide +kernel) (by decide +kernel)
#print axioms fallback174
end E107Copy91
