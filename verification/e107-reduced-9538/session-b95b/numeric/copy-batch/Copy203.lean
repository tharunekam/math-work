import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet203 : List String := ["(P&41v(p>R5o&=T3DoTTZg?RT8((@rK{","=ppVetpp[5VH>0bs?[;VDcRW>ks_T{BB","))Y,(3LG&je,C6Bmolp#li=o&,xs~$'<","VQNWx1p@]_0@.^2<^Tq*u/17m4,06kFW","Q[)wqSrY?6@o8_kAs`}*P1I[u_Y[/AE'","hmo:~26)o@0RIH0uYF4P#KeK6=[,Y'.Q","pp22$0`h5&gJ9ik14:Gcw1qn}P)*~:o.","OnjhoQGi@*Fz7)/RgQ)jZ+tA*k[G4O>.","b`Dqnubu%ISRu_*l/,3P{1a/t7g0k4ga","=8jEuqphN5?7K3/.vS8fClOC6_C?j,_x","R1D]O:>*3wa?|TzlsZ)#A*PFR_H2QQ@}","PLP4=#3#e&'V6/:QzvNZBsI<0+;?7(bx","emlzt`7YbZ38;iSb.{e@'B>-nj_'~%F`","cV3EDSO1eT`bm]9Y,H7dv`U8yMkq7`%j","3,@79TS+NP5@Q7XyfdOE*#"]

theorem fallback203 : Refuted 203 :=
  certified 203 [3,212,394,551,683,792,882,955,1011,1053,1082,1102,1115,1121] packet203 (by decide +kernel) (by decide +kernel)
#print axioms fallback203
end E107Copy91
