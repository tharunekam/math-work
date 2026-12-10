import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet890 : List String := ["'PL.)7s5;^ik}(-S+j_Xnm-3.KFdT[H;","{Hj%5R)[GU~><Ro8t{SF}itS`B:.A[j9","yRt?v-}L4#&(<WPG~xmdLHkwRnQhR(Q9","?-GAKE:aee0{4]()hXWPt,}F<'(j7&$#","2&t@e_@@N^W=LW`-R5HBVV[t5=HWj1S@","$_@Xg4$5(ZU@_:3%5M4r:i7y>5HUH##=","d$|nf%t*XM)'qKxr;#QBMKSTKpY4-3<X","`vFjMPIG$h0Bfj3QY6=Uz'tY8)`+~#s{","s1G{;':ks+'*_6h.Mh?^l&z1aG;WwEuO","%[QTv`h4>L~_f/qfRO220@nQ'w~]GE]:","a$L@)BW/xc1KUrGaJ8g1-t=>T2MM&vc'","H5*2%t~$U2nhs8m}l4e|u'R7(#}g3#'P","[JINL$g%G=-5%6H7ax&=j;~/~+iXQ3Bl","J4*9VEA[AFqu>w/)Qo{iTlI017xn1rPu","xa<y_uW3YPP4emEU:rNf]@9XhG-IX7@_","]_O+0e]8,BZR9P&2([/BV5d)WXB/)6t=","h+3pdSGVSB{Qf7Fb3+^V^8"]

theorem fallback890 : Refuted 890 :=
  certified 890 [2,212,395,551,683,792,882,955,1010,1052,1083,1103,1114,1120] packet890 (by decide +kernel) (by decide +kernel)
#print axioms fallback890
end E107Copy91
