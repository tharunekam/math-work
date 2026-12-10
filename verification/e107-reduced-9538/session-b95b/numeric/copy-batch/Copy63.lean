import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet63 : List String := ["'#5fA@CQj9b$g.?..cRLL|C3r.T>XE08","-7a^.w7VY3P8E-&pHC?#v^]>VYt1R5k<","?K-^5=GWrUR>Ite[5H?'zp^I1Z*^9&/W","Z9*-3z3;mA#BS_l?I]G-An@/z_n';n;&","ut@-4/D;q9BH/ZbT+{Ew']O^mhQj.4=h",";6TIhT}y%bbRy&eE`MVVeIX$~vzK?.:9","ZTL>+(yjdU'vdS2<)2nB[6ZJgr8<zhy2","hwS{/|jL?%*0>cI.|0{ZA<E_J^WLG#gX","0va^Ik?A[20.uDH=k77wD0S:})D2r,S(","GSU'l.M3'CPum1$Zf`_Ys&SI3oLTD#qm","cO+bO8W#M,&5^.%w4ss,y$"]

theorem fallback63 : Refuted 63 :=
  certified 63 [3,213,395,550,683,793,882,955,1011,1052,1082,1103,1115,1121] packet63 (by decide +kernel) (by decide +kernel)
#print axioms fallback63
end E107Copy91
