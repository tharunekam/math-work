import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet194 : List String := ["'Ps6BkiuC$8;n*w?;i.{lt1$p`hNAWZ9",".P%+8ylR<T28ysVmuil1}'HZY}axryoR","0I^=|Y16.o=^L?xP{qO1Xl5pS,3zQ1Sk","+X4V6n$VU8uI-A.i`HST__Xx)n[F8=MW","u1j@H_S?u[H:.Qn#j@D#qr3W(3p7/732",">.Z((@441EyX-UdtE5}alu)$Rzw$/^:_","]Or=f;NXOv4dXnqNV_^:=R.SgmphbPc'","ahM7zEnbU2T@(_VV|.y0,HDW6PSL,k9/","--/;/dF0;F+c}JQ4.{sw1$@<P?iCH7hS","%oi&X;IZZ2PnY=x-P%GR6?Yc>e3h^0s^",",qg$?I4M]0E(X-{0H):s{'mPVb,=8U5d","l#hS;=lOn68Wf@3:1sx'5d:F7dkZC6#I","C?q#~R$UyY?2$e&'.#"]

theorem fallback194 : Refuted 194 :=
  certified 194 [3,212,394,551,682,793,882,955,1011,1053,1082,1102,1115,1121] packet194 (by decide +kernel) (by decide +kernel)
#print axioms fallback194
end E107Copy91
