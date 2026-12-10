import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet525 : List String := ["&#EfA@N@S.e$w[p.mvNLk^AnZP<?_oW[","Qy7%sFe=m_W@?1-zgJezTw'xldImAe<%","=G@BL-#0h-{b+**Q:TO0]'PJ$VYz=Qbo","1<R8yeIIcMUQ+:vlEcD;ssw;+)2]ohk4","WB?SBMcrZu]Hqn'YH|9%rk.C5d5;tRzC","besm&Su7M1-k,,+trw'j$PNWx1p@]_(@","I]M;8S&(;*v+U)[t5k0#s&3%S03'^$LC","k19?7g_<lH]Wi**byN~Y'(odv%R,r;+#","}yCS(#FlS+Q9'6gEF)iD-D~-bb>^/ntX","5>}'TXOWoD.l?38/mn-|CQE:k,)V<-X-","*zppSQ5,0b$S.+(K;.a1:Fp&$ISt7-~9","wzj1$#"]

theorem fallback525 : Refuted 525 :=
  certified 525 [3,213,395,550,682,793,882,955,1011,1052,1083,1103,1115,1120] packet525 (by decide +kernel) (by decide +kernel)
#print axioms fallback525
end E107Copy91
