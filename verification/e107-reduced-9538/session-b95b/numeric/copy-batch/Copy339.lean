import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet339 : List String := ["(#D5E`J56h,<@^B1wy[OrejLDI28oln.","m:16sG]TU$8Bu1j@H_[?)]i:IPJ}%zkj","##`t@&Y&R8hDc,g;Cb-Nd%)S:NFW+#hW","+z(PWJx+fi%'=zQz4nx&]%:Xv;7.9pi'","DyYtab$Pd6HHegx<o?(Rz/l6,_eDf0=h","kcCKjIAbKzWv<>y,bH01z@Oz0etsiV/n","e;<W/$)@&#~-3HamhC>:xPs8k1}?I?G7","Qc;2TA(at-sd,w5z5v^85e}KKV=&~Lx%","k+_Y8Er.KjFIu#W+)4pAHVu3D6lB-NS%","MM_^q?uZ'Z<6vD}+l>;Z,6_QE=HWk1V#",".7z/I^/OUY0yW^20F_8bD2ThkR).rYO3","`6;jh<bgYHn=pNIi:Av_;h&qt]w])ZE@","RL?oMhUS^C8]A>;Y2b0xr,A+vSzEQEP/","Fm_j{x'T#&?bnE#i/)pZ{w&.3BEMZ*tD","0O7p&#"]

theorem fallback339 : Refuted 339 :=
  certified 339 [2,213,395,551,682,793,882,955,1011,1053,1082,1103,1114,1121] packet339 (by decide +kernel) (by decide +kernel)
#print axioms fallback339
end E107Copy91
