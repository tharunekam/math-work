import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet53 : List String := ["U9?'t90yeH{*(a#SV8H@QC8p}_+B7pjT","T4?Q};s'/dXH$ja,.^E9^ac5XZQ7XCT_","@y,07kHWi1MP$Uqc2F01@dL$v1Y@bGnw","6^T@s)R/HY@2&W+&*h,>BUFH_E*q4D~Y","XjFH+c6EmB&#]VMNFk3RA22stR>5q56m","-d,$4h]+q0K7PD9m<.xMB}.P_N&qWQbT","%&j,/Cj_)+|&deyJ3sPJz:&za#nHS>t5","OWRa///9S?i<v=+sTP3vL)R/kPpYXH6n","3M1ewH/KZs(LY{VCrXA41sh7vD~S{c;h","KlA,F^3/FR63a@@_cRy%^$a{(nYF>1zs","]KRVdjAeW9/P3'/x=34PsxcSv=8hGF)P",";$8P&(B9?1u7RL>.UajSPmkGFVOF#S^X","fB;dAI:ze@@'0q?DAfag-)*n>:Y/L/+<","QhgH-KccW.|Q#%XkU42b3KMMrC&E]_5v","ebj*vIG/^AerO.m{VLp&8)L/t;'1]1'b","no&ahwyY|#_.[2[=_EZ[5C4$"]

theorem fallback53 : Refuted 53 :=
  certified 53 [3,212,394,551,683,792,882,955,1010,1053,1082,1103,1115,1121] packet53 (by decide +kernel) (by decide +kernel)
#print axioms fallback53
end E107Copy91
