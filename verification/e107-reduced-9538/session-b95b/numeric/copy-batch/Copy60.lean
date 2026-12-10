import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet60 : List String := ["'#?Tg_<6~=+0PX#SdcBHRfMC.*)u'|jG","`|otS]3AA;gGn=[Kg_H@_^x=BU:,d217","$#[?o=+0WW?LhSJ*AyT@Wc&uYE[G_N)i","S]4oh7gG|Dv*+#N0*w$C=yC:tp}oSn))",")@%%|A7;i:%]DI7w_t34NyO]w+1`'8#H","<cR9i=C.9y<#9pf@^yWJ0Emc|aA93oO/","Q0c>[F%p2_3?C.$P9q%<4UH'd<a*?08X","E`HSJ<[)-Krs_$R>jNA<1i(sY1u)0&>#","Z/}}XL@:('?1NWh*NI-hh='uvj%cS%l;","ZCA6[VU/XlDiATYb^.h[)4Q9mcs;=f?h","^;k|e;TiwbN5q=Ih*$j1BkT`Z@8R(#"]

theorem fallback60 : Refuted 60 :=
  certified 60 [3,213,394,551,683,793,882,955,1011,1052,1082,1103,1115,1121] packet60 (by decide +kernel) (by decide +kernel)
#print axioms fallback60
end E107Copy91
