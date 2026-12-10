import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet928 : List String := ["'P,I/|LPVv4S}'|C>+M1F$zr|nm=%Zz|","5Y)VB>5:$)n%rcg*aK.X*gHNz/@w>8AB","v?AU75KIVIwm/#Y1{^]>1Xt1*-S1m4,0","6kFWh1:G>m}-d$>#.NSC@LlN'qepv+@K","-^vP3S,,a$Nbu$?wBgL.'6s1TCe7#%s`",";,EY.@}0q>-vcrP.7,yZ<7^)hzDtI>`S","<*Gk-zV_}>Mee;W+',yjL/EuOob5>HQn","nM:Zx3aG4?@;Z9h_(dX`L+:S-?UqDT@O","nS^|jQksUSFBIh;F6:Y<B6d>0yArt_vF","V,B_}`6Y[^VTiXPb|E%[q8MH#m)Stk$+","#U?T@GQ%R2{ciH50~(B8HBVV,0(BHRF(","6+H&TBD0sF/2z9n#zGor~3~%N2Y#SCvf","ud4_2B)D>c}VFl`E9=(bT8d(a>uS/bkI","9:*v`[@:O&u&;bB)Y2jT]'@bXL<N|@*c","OH/V4B0T`NoT<lqg(LwE#6LZ=N"]

theorem fallback928 : Refuted 928 :=
  certified 928 [3,213,394,550,683,792,882,955,1011,1053,1082,1103,1114,1120] packet928 (by decide +kernel) (by decide +kernel)
#print axioms fallback928
end E107Copy91
