import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet569 : List String := ["'#X2}d~@OuE*&#2,7*pG[?~;5,5XH3%p","z6v(LP2i3_&#WBMzg*O(vw0WQRM;1b1E","0k[F8=MWu1j@H_[?)]H:eO%|d`K;+VYG","<4ddG?fRZhI'R)b_K98[7^+ro8e4Oh:*","'pYQjP%|Q5(Zd9PYXw9,ui%KXl7bEE-A","/`o_X@07l>^lguyb{QmQ+U(-T6mndOi;","1TKbz@FdY_'qcG/JZ,{a47*#zr{2P/3V","Fp7RY5#yY/5lgo{^EIKEt`*-*7mJ5r4i","7LcS;dPVR]9;1O8M-WVjlo&amWZZZLTi","Kq3i6UOWt)xEv<fCt;LUty]SSjY0%=~T","ZW-F+Cy@2}/%p@istSeRkg=hEpBA|#cX","L374$jdh)7)5{k#T7&NWRE2#"]

theorem fallback569 : Refuted 569 :=
  certified 569 [2,213,394,550,683,792,882,955,1010,1052,1083,1103,1115,1120] packet569 (by decide +kernel) (by decide +kernel)
#print axioms fallback569
end E107Copy91
