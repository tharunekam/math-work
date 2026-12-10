import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet825 : List String := ["T97fA@Y/&EeQs[g.MvOKcrQmnW$hD:W8","3BMV=QGUMa{AT]Xeq?*ZD8k0Wn;^eh~F",",&FUF<ML&#s@a_8@>^M;8S&(;*<&+##h","&sb$k[I.~DfUYvPkc`]?0-X.>nc.p;w@","d,g6--o_eS$_`Kku-wjuJhYFG:lQ<YK#",";;]$=H%E0O2Q3/>WESZz;wf/9=N/+G@Z","}lIe$R|1%(ui)#-6N95;$w?[99Amp=}f","J8nu&+u'Vow`90pkuR}u?hs%zdQ0fHvn","Y_{Aj85l|V&+]n8l~1OhRg>+P6WH3jfE","LS?pq+[?)3##PP[7MIF_t:+DA;Q^JAnK","=kaFp&$#h-O80pj^:Y6.a'8J4z'%IeQ4","F#R2q@SQETrWV*6kFWh1:Qt(+$I.3q@H","&vfPJG~[W5&Zo|U:*=*)TRgB7(N,@@as","~h[RKm*7D7o(n4.PM[h*d]0knQoIac5^","EqSR:MiLojq4]-TE%00NvSqK-uDi[AbM","ZA(qs&TT4p]0/I+j$N=9Yz"]

theorem fallback825 : Refuted 825 :=
  certified 825 [3,213,395,550,682,793,882,955,1010,1053,1083,1103,1114,1120] packet825 (by decide +kernel) (by decide +kernel)
#print axioms fallback825
end E107Copy91
