import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet579 : List String := ["'#D5E`J56h,<@^B1wy[OrejLDI28oln.","m:16sG]TU$8Bu1j@H_[?)]i:IPJ}%zkj","##`t@&,=R8iDl,g;Gb-Nd%)S:NFWbhot","sW|4Q-0/[,c-k}mi-Owyua_U'd^IbX-[","41{$_:K+9jUR3>%#ox~m6Wi.hjy'jCv`","ApWh=aHgI|*J7;GF/$)@&##[dH1n,]Qe","@]o$0#P{:{w<TK@R2mz]1C<dOIep1xyG","Q_Q>;8ks{WsG?,q<@2Cwa&5X%9D2N6V&","&%u<RhzJe]#&=ND/0pU<LzXatJX^(3zQ","16NV?|Py1r5Vsp^'D41s.^9kMWyDe[(:","t2fE8Y|h-bo/.;2@FaV(je79K|ye^rJV","BPlmtdjbp=^+f*PW[8pI`_5Ki=H|D]/=","_#u&cVmBbp#.DIUFN6umnG):$7.y'T$S","4Vsl5p:bQ*&;xS|]U'.Y4B,TtR-k2'TY","Kb>?P'[#"]

theorem fallback579 : Refuted 579 :=
  certified 579 [2,213,395,551,682,793,882,955,1011,1053,1082,1103,1115,1120] packet579 (by decide +kernel) (by decide +kernel)
#print axioms fallback579
end E107Copy91
