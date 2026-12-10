import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet543 : List String := ["W9x,YKY/m9mQ4/b/@8ToZv<_8S>@U.$/","(,Y]oT^YgcEI~Ma>xr<#f^<>rXK)*-S1","(@.r`1JESxChF?f(Y?=>)OFYjLa>G}~d","+:t.ZKa']Fz2bC>+zN~YVl-+tF(EJbwm","/QcRQ/ieKGn=#hO=LW`-R5T_#6i1Q@6$","CCz5K;}[fv`Gj?u4kj#$)Cl_v73JUz'O","VtP?-6#)H8qT&,'#YJ~y)5y:c>T`O#O`",";CA1&8dIxzz]Q7y$93`-De@Ht{{>O$2+","B@h*aJ8'~x'''b%&5><a%O|1hb0his|:","zhq%,QYI3qw@`ngPR?kv%)]Qh'sDo&WG","/2(:UdVDBK3r/HHRDI$qYc<7{Hko9EAh","o_Dd>:6pjr'h)_2RS&A@AIG^@W9n(-i5","1|7)UM6hu:5iE&Q8~1~:U4Iu`>kWhIrx","-|e5n4wX9=Dj,A~$T[kh8l&U5FpswXB%","W<uV0,rU:AxrM<u?8F41C6in9dJIuQS$","ddbYEIzUA]()~63G<(;tg_H@J)g%Ipn+"]

theorem fallback543 : Refuted 543 :=
  certified 543 [3,213,395,550,683,793,882,955,1010,1052,1083,1103,1115,1120] packet543 (by decide +kernel) (by decide +kernel)
#print axioms fallback543
end E107Copy91
