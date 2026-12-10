import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet10 : List String := [",PPxh?gL~v$06W4P.^5=@hrQ'{X`[721","$@=V)/or@g--BCw]LT?K(S],nnfFd/&e","wJ/l8=NWw1l@T_l?)]d9$O)^&fk$@tnd",">>6nG0m;IXq,%7E>d`*jV{>QX*6I]Q2F","_hQiN23=J-NR3&@vT@~QQVc6x^)[g,R:","upa&o-lLKDY1_couc20XQ;ST~A]Tx+fy","_gc2N:-,75&bn-:V2X08rb,0'B&_#?>-","TgP]VJoFov:E}fX.ua7Pf<)%`*(ANh+C","HGBZSw*vI{[5NxwoiwN?+c_K8E=#p?]@","-q2?wz#:l{oF1wSVfV'3sFbdLTXX{qj5","D4VEu/U<?UHE&=G^.N-n[t.B2_3?$[,.","O[*^-X7IL)}?|yc.M:~v)pB4VTF?Sf=P","83Z`,#8T*W|1v@&<v370ne;6:>M[*e2V","'Ishf'](1<TKcw1q7(q<)ADe*&hT%pNQ","*UaZS+1uMIMYaxKsc?G]_*;2,A-`0D5f","cwUPfo)(ui{lprNY+g}x;?C:.Oge#<M+","sFA/BJd&9fYSYzM+%w48~hUT*]p'$&^P","-G:2IYEUq6'0]X)PewkD`Njpbm./0n?:","YS5(3+Z_MC}l%5+u9EgV~Md=$^cQG]oa","?DNhpQTCiWl7v@ts>.n%r:@K^t~AV)a%","eGx<g@VIE>FgYU,EW*L7dc)Lj)RYN1H/","fZ<`C&NC4(75.bFRaCM[Bz@y2y&;q1*>","`cZF0f?H,g`t>nv4a^1'{4]BzD9MFZn0","E@1x+4)B+ZFbbSQ`iY%5V%6[n5(IRH>S","+szQ4k]OEb_+T3;^Yve?.IDSULaa,w$#"]

theorem fallback10 : Refuted 10 :=
  certified 10 [3,212,395,551,682,793,882,955,1011,1053,1082,1103,1115,1121] packet10 (by decide +kernel) (by decide +kernel)
#print axioms fallback10
end E107Copy91
