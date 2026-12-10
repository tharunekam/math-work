import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet568 : List String := ["T95wJ<a$b:&PA*6A]Nu]vb8*:{t>-DHJ","M[q:}rY%M6R)NbC%svk}LeOpS'0BZm9&","/0vB44`6=8WOi;1TKbCc'dyQ^?WLT&}A","m4g6WB~Wl7CNR?&b#le{k.)6t=Qn{<'U","|).WvHdoG=*$rY,6GF2e(@]t7kIWn1[@","4_;?D[C9LWIAo-K=T`>|4EC)>b7Px9U.","fDh?3dr-gSVC(|8@-}cN7Xmb-q#d<7z1","$ScZ6ZH^Q>j|8Vb_&Kx2YSqa)b%oZw41","D4pIZ,{a479E,+@/ibJ'5Hp)j*eTPchR","OcAKZsEfDScSFRj*~vMx51-VWa(CfNOh","jn8=9bm(|}%z&v}b3%(*_e#;)24kjSJE","c=`7Ex[z6=uC.G5-8MqJmSI*[TG$X*G#","Ox7*@XO?LWgg^skJnh@oz.'3vDDn-$de","vC]8'pXv[&Mwv,>GFl'w~W:R8l+v*o.p","qu%iw,a1ke}2WEULS>O#Vzj1Qi%#"]

theorem fallback568 : Refuted 568 :=
  certified 568 [3,213,394,550,683,792,882,955,1010,1052,1083,1103,1115,1120] packet568 (by decide +kernel) (by decide +kernel)
#print axioms fallback568
end E107Copy91
