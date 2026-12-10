import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet57 : List String := ["V9e(l9|xKHxnw1$QW1H@Y/8p}_I(6pjT","T4?Q};s'/dXH$j/z-^E9^ai#VZQ7XCT_","@y[t5=HWi1MP$Uqc2F01@d=n(fuLaGnw","jTN@s)(/G,|0&WB|)h,>BU,6fH;uPK;I","dmg@Foqlq=*^z/la1fUvJm,lXXtbkGD/",",5As~o^XKCT#NVW/};.y$5KC(Bwd-0Cv","FWf12,>5T@@a]V4I<?1X^MyytREx/+X,","v287^ryX##SC:EAWZ16/K0]2vljZP8{M","+?UW&wPTEnCfzd|(Q912#IFs=;Q8yiYF","JjAPC.hEH#{St9s=LF'o>2*=7@~%h$QS","t3}9]F9=,b:4:nsf$0QLySuSXHEEaO~+","Nf&L#:j7JWo1Y@,_+?M0Do+tW[{c,>_?","iZb5-VB?-I4p%P1E6hMzT8wM/f6@a[J1","b(8:d]2*&';4)_R@c^Q?E=d][+4(Tos`","|.>,w@,&o__HABx/'`*P8[~);^(e$H1%","F[r,poL'Ep13x6wJQ<y{7_KmTiPCJN'U","A{d{)d5j:35t9G:;fEP=TC9_o&Q{]$"]

theorem fallback57 : Refuted 57 :=
  certified 57 [2,212,395,550,683,792,882,955,1010,1053,1082,1103,1115,1121] packet57 (by decide +kernel) (by decide +kernel)
#print axioms fallback57
end E107Copy91
