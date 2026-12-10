import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet894 : List String := ["U92w{EOn&E9;|[)/7ClUlZTb9q~9xrD8","?@'0{`6in,T.R`AI7_X]O_$UD5PbCb??","mkb?W)wC6*j0<w%nbc)H]joTR=(tvFh+",">6P80p@6_aJ?Zahw4%0mq46z)n[F9kLW","t1d@<_K?e[C9$O5KsVW0)6=amc~j%+@l","mlx557z17@=vb]jjd:PVT_Yy'/e't>7a",")7&#s@]_((RxiT&#<0ECRg7Z=_pU-l8_","^,2GFT83{ciifLvb;{BI6mtr6aIqsZ)#","A*HFb^K9ySL>+(efLJT4;tx*'3T.Y0p;","RAs,7qY%ruV<+ZlP)'+V8i6L$Nn#Tz=?",")Q;psDOG'iQ+KSH48M^P0#"]

theorem fallback894 : Refuted 894 :=
  certified 894 [3,213,395,550,683,792,882,955,1010,1052,1083,1103,1114,1120] packet894 (by decide +kernel) (by decide +kernel)
#print axioms fallback894
end E107Copy91
