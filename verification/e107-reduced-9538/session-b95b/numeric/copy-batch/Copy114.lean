import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet114 : List String := ["Ug$4:v@bXI*S0$UCp2mH8/n3%md<@d'E","b{Wxp2l+`<*3;NTeJNeA$cz{NjoTSkZ^",".w6)Q4'#~M+?RL)E[aiC~F;';[Bz)n-0","9kLWq1^@8_C?4[#90lAA^l.2C5:F[|i?","MK'1~psbo){Jnr-UlbMWYMi(8R?K'ROT","cqY'%DO.^(7.(s/H1%O7C<##?dYwk#i-","x)z]$]jv+S>bhH`ZvK0N{*r$Nt4*.KkG","u@;^>clZ1?wW>8]V|),33+@7]-[s<e3:","RV&cavqdV[f[K[b%0C$B'#TXXFfA#+{G",":2c;t=h+>6P8|M;=RL<m<aLczK`MtJ*K","jWt1d@@_+'d$MTt&FpQ9<sPUyTx:^`.,","xdAGIb%#*bn``yc^W[kRQ3ZCk<0i=%]l","u0_bKANBh{<Qg*tDSFyKgE@.{kc;vkW9","#3'36^k}I)H/]NNy$]w8bhr+%67;`h1?","b&?8nSVoF2~W@Uu%J*61yR`o:0vqK]@b","Z*R'Kn02B>}B598Tk=BbL)IkMb1?;69#"]

theorem fallback114 : Refuted 114 :=
  certified 114 [3,213,395,550,683,792,882,955,1010,1053,1083,1102,1115,1121] packet114 (by decide +kernel) (by decide +kernel)
#print axioms fallback114
end E107Copy91
