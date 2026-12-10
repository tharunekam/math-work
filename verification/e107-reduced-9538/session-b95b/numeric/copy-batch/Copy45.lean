import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet45 : List String := ["W9<Tg_&X7>Zt'-WU,k/WeOx3xqa@{ZQ7","6I2e(@[FKqr{;6o2+^',TC3<;UCtD6,b","}z}dJ[+w)tgF1q;69Igi}y-^&w[#7'c:","?K-^6kFWp9>1`#A)fITe-U5vJb}Qr*?o","^_o+-^Q06TBXZ?4]w@m_kBc+u3CDM_)-","}L:A)EL[C9w9^I(n`ill(P&^3Sf.Aywl","Wd{B]7RLihtzFMag~Y2ik6>d%>8pJ/'#","~MC;RL)E',1,%A?KeIVs+qSZ?WW`Yn5q","p?D]/W7DlDc6UAwgFUW&)+{1VzqX6|hI","WYjw*hhEeo-<O>T$SIOpA`~Pb@%|WqtS","^gf'ddf3U)<u~IB-i@si$j=T*5MFWCS=","xZ5n`(aNX5):MJ,d91)'+)@,/`mq-nbI","eYW%U}X?+Z&HYA[d$s.0Mmo_]Pa,Ij<a","X&Pbw$i*'1AsH6,=dlZFKC/_3?,#"]

theorem fallback45 : Refuted 45 :=
  certified 45 [3,213,395,550,682,793,882,955,1010,1053,1082,1103,1115,1121] packet45 (by decide +kernel) (by decide +kernel)
#print axioms fallback45
end E107Copy91
