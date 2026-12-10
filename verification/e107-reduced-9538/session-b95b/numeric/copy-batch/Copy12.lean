import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet12 : List String := ["(P41y[a^+/QsXUpBNb`MFZvaH*TWgsUS","^+Y]c^S@8dO6#]6]n^66EgJ={m_Z{S+d","g=-,75?UV+xm/#L@o^W=LW`-u/17(@,0","6kFWh1CsOA6i%/<qq>%v6nUF]NDrL5|a","Bzhu=sAeP?BCf;%/-NTsl.9Eu_%IIhs8","f<6J8n+uLy'#c<0s<KU/#X]`tC.'MR?#","@UUFZ%E]5K%ST%Q&~=UQN1D/iY{5PR:?","&-OdIb#ITs,>J=Vo,^&l2HfWv2HSXca+","q^Ipp?oJX3Z?G,8TK{@)YQy>c)Q0C1$F","|xxvSRu_n+O>^H0^tTA=v'W8iA;3$$j-","oe3_]$rnJ<2Q}#TT'#]Gm)Q[Tx-XN$/`","LMw6xUTydRtj]`,Jq9rO<}O?GG(kvYG1","JEx;*3sR:klDT_og/^Q[%|hh8c{P`nd.","-F))X+GMx(5<hB6KJ*W=0nw/=hnD-nt+","n0kO?DDI]iy_agM^/h(.H4eJxDqDUQ^T","O^U-"]

theorem fallback12 : Refuted 12 :=
  certified 12 [3,213,394,551,682,793,882,955,1011,1053,1082,1103,1115,1121] packet12 (by decide +kernel) (by decide +kernel)
#print axioms fallback12
end E107Copy91
