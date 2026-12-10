import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet921 : List String := ["(PYg`VJ{+;4qY&R8(Nq>kJJ/%#{bigiJ","+wp0Iu>FY<LGtpwm/#Y1{^W=LW&(;*<&",")n+0@I#bSc,$E'yV2GF2_X{={w=+kjld","QCv4dF*)]EP6n90NI'V*OCpN6t$6=5Q9","GxPGy>oZx:B]QhCN]A9AtQFclr`XzgLu","aY}:JC`<H6@$hqXqwm|%}xN=9&M)^tyS","B#o7Q#riC9aXpEx8y2cEzFNRp'j-gAUq","uoA0CO3S<-isaB&t]4DPfqZjk5bI%#Ar","t_vF[ngLz`6Y[^U']pO4}E=7yyLH#m)S","tkvifw9T@Gj^Al9Y|2?9/E8u;#0,r*:s","U)Q2c@D_[?a'(&ljh*A)kSO.2T,$;B8$","o)YZvEP01;ZJRMOcc[qP{]M&fhpCpCNv","][8Mza1B$|@/A&t+A%&FB]4$-I/20|vR","R>;doQ{3t@ZI^h/^6]@:D7u&>bc.=*|>","O#,+$#0yArh*Z`u?S0(6tE^Xmc61jE]2","6j^+b#4DMvwS49)4(v&pq$C#.07/PW3Z","uox>/iwC#9g.2<v36iQ?vQ'6i1$#"]

theorem fallback921 : Refuted 921 :=
  certified 921 [3,213,394,551,683,792,882,955,1011,1053,1082,1103,1114,1120] packet921 (by decide +kernel) (by decide +kernel)
#print axioms fallback921
end E107Copy91
