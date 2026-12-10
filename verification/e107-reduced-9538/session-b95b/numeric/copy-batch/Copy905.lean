import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet905 : List String := ["T9.i;khmhU%QqZ0#'su{DLh#1YC[gs._","/1o4R:-ho1F;IG@]Z=W@KeOk$qr'?kL/","-<=+7(>HQn*2yVO7rDrpOVQf5kyd4G+k","@g1D1Gw]LTrM@NQ_06Z_^:<%`k*C'd=T","VIwmD4M@o^W=LW`-R5k<(@ZF5=GWi1Q@","[QI'c+d>+EP4&saEI)m8un)pjr}1o'_5","1%n0b&_Ag.yjsWyF:WOc5c~H|@h3LG^p",".4J(pdM-h9}mkWQEQ2u^-)1dOxvgcOex","qqWpLz{2~R,#^HSIX}mm{O/8lcDqZMQB","6dYEu:=5|5Gk`OOO/WD/#5|3IjAPcU8;","}$YPS<m)N0C#/p1sz'up^tU.t(V)^t(3","D>ZI`)??p0$d{u_oefP)TFE<eEI;fD;V","w$#{[$urFBIh%i#;Y<4@+M#l4$bcydF5","Ji=IpsphbP({)t;9J("]

theorem fallback905 : Refuted 905 :=
  certified 905 [3,212,395,550,683,793,882,955,1011,1053,1082,1103,1114,1120] packet905 (by decide +kernel) (by decide +kernel)
#print axioms fallback905
end E107Copy91
