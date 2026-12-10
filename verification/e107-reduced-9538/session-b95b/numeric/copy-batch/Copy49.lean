import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet49 : List String := ["V9S<K+EQ:U=%j]S@`+B@/FHLf@RLM+$H","hB|P$w@Tc9s0c>MIgN^CRfT=ZX?FyEic","?Gq=(7sF@k3d%5h84ssf.sS#c:;[O%>>","((`6vIfz{v=a.43kVjDS>|@o/wPn6&&W","/04)2$no&aqlN38?GM'vnb.^8kJWp1`@","<_C?4[#9:-bjX?E/s8G[ZL:nrVdTiX$=","~2OE0/L{vXfPEkEB.SP)%2GT#:rFd1jc","t&]jqEv2iq5hn)Xz~<*^#XL)tD6^n;?z","(n<ME1zsELi4Sj@7w:nRZ(zQ+}Zx)62F",">c;[j94&P-iDwF|lbInl;y-^|rFhk_#W","c9@O86N2Aa$.70Fp{]>a27d)*nxa7&]Z","t,<*KSL[{;'.vrz5)7t%WjsYQL}B[OGO","](<mfEw/O+iPD-u8MKwf4P$j0knS@-Q5","ObG^@l*c5H=lM=`MO2Cizg^GQ*0N_?/t","0;sV:?gNo88[Z$(eXQ8Fk=Yq|DP_#k~V","}>+En(>$Q^:Izo)B4X}jM$=5DuWMhT'U","hRQ0Q$vqBt?S#Zn-"]

theorem fallback49 : Refuted 49 :=
  certified 49 [3,212,395,551,683,792,882,955,1010,1053,1082,1103,1115,1121] packet49 (by decide +kernel) (by decide +kernel)
#print axioms fallback49
end E107Copy91
