import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP002
import TripleFullP044
import TripleFullP010
import TripleFullP007
import TripleFullP094
import TripleFullP005
import TripleFullP056
import TripleFullP121
import TripleFullP112
import TripleFullP100
import TripleFullP065
import TripleFullP136
import TripleFullP139
import TripleFullP138
import TripleFullP101
import TripleFullP103
import TripleFullP128
import TripleFullP039
import TripleFullP080
import TripleFullP003
import TripleFullP033
import TripleFullP110
import TripleFullP115
import TripleFullP092
import TripleFullP068
import TripleFullP009
import TripleFullP042
import TripleFullP043
import TripleFullP111
import TripleFullP020
import TripleFullP132
import TripleFullP129
import TripleFullP029
import TripleFullP098
import TripleFullP034
import TripleFullP095
import TripleFullP026
import TripleFullP050
import TripleFullP108
import TripleFullP047
import TripleFullP067
import TripleFullP141
import TripleFullP113
import TripleFullP127
import TripleFullP015
import TripleFullP079
import TripleFullP027
import TripleFullP086
import TripleFullP117
import TripleFullP116
import TripleFullP114
import TripleFullP062
import TripleFullP004
import TripleFullP096
import TripleFullP024
import TripleFullP076
import TripleFullP090
import TripleFullP052
import TripleFullP093
import TripleFullP120
import TripleFullP104
import TripleFullP059
import TripleFullP048
import TripleFullP060
import TripleFullP022
import TripleFullP063
import TripleFullP102
import TripleFullP070
import TripleFullP072
import TripleFullP126
import TripleFullP066
import TripleFullP125
import TripleFullP097
import TripleFullP057
import TripleFullP012
import TripleFullP135
import TripleFullP006
import TripleFullP078
import TripleFullP071
import TripleFullP134
import TripleFullP041
import TripleFullP085

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240216074119 : Nat.Prime 10240216074119 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,31,701,1789,131701])
    ⟨p2,p31,p701,p1789,p131701,True.intro⟩ (by decide +kernel)

theorem p10240216215967 : Nat.Prime 10240216215967 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,11,43,101,479,8287])
    ⟨p2,p3,p3,p3,p11,p43,p101,p479,p8287,True.intro⟩ (by decide +kernel)

theorem p10240216270519 : Nat.Prime 10240216270519 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,13,5639,23281579])
    ⟨p2,p3,p13,p5639,p23281579,True.intro⟩ (by decide +kernel)

theorem p10240219368721 : Nat.Prime 10240219368721 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,3,5,11,4003,322997])
    ⟨p2,p2,p2,p2,p3,p3,p5,p11,p4003,p322997,True.intro⟩ (by decide +kernel)

theorem p10240221317057 : Nat.Prime 10240221317057 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,43,3721010653])
    ⟨p2,p2,p2,p2,p2,p2,p43,p3721010653,True.intro⟩ (by decide +kernel)

theorem p10240225562513 : Nat.Prime 10240225562513 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,11,97,599825771])
    ⟨p2,p2,p2,p2,p11,p97,p599825771,True.intro⟩ (by decide +kernel)

theorem p10240225619387 : Nat.Prime 10240225619387 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,7,37,47,60087463])
    ⟨p2,p7,p7,p37,p47,p60087463,True.intro⟩ (by decide +kernel)

theorem p10240226365181 : Nat.Prime 10240226365181 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,283,383,674833])
    ⟨p2,p2,p5,p7,p283,p383,p674833,True.intro⟩ (by decide +kernel)

theorem p10240226414903 : Nat.Prime 10240226414903 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,465464837041])
    ⟨p2,p11,p465464837041,True.intro⟩ (by decide +kernel)

theorem p10240226418859 : Nat.Prime 10240226418859 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706704403143])
    ⟨p2,p3,p1706704403143,True.intro⟩ (by decide +kernel)

theorem p10240226612531 : Nat.Prime 10240226612531 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,1024022661253])
    ⟨p2,p5,p1024022661253,True.intro⟩ (by decide +kernel)

theorem p10240226782493 : Nat.Prime 10240226782493 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,365722385089])
    ⟨p2,p2,p7,p365722385089,True.intro⟩ (by decide +kernel)

theorem p10240227094969 : Nat.Prime 10240227094969 :=
  prime_packet (g:=37) (width:=45) (qs:=[2,2,2,3,3,3,3,13,17,71505971])
    ⟨p2,p2,p2,p3,p3,p3,p3,p13,p17,p71505971,True.intro⟩ (by decide +kernel)

theorem p10240227614117 : Nat.Prime 10240227614117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,31,823,100343233])
    ⟨p2,p2,p31,p823,p100343233,True.intro⟩ (by decide +kernel)

theorem p10240227618989 : Nat.Prime 10240227618989 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,89,28764684323])
    ⟨p2,p2,p89,p28764684323,True.intro⟩ (by decide +kernel)

theorem p10240227939827 : Nat.Prime 10240227939827 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,19,84697,3181691])
    ⟨p2,p19,p84697,p3181691,True.intro⟩ (by decide +kernel)

theorem p10240227994133 : Nat.Prime 10240227994133 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,1181,2341,54469])
    ⟨p2,p2,p17,p1181,p2341,p54469,True.intro⟩ (by decide +kernel)

theorem p10240228003903 : Nat.Prime 10240228003903 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,13,337,389569657])
    ⟨p2,p3,p13,p337,p389569657,True.intro⟩ (by decide +kernel)

theorem p10240228022329 : Nat.Prime 10240228022329 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,3,137,1038141527])
    ⟨p2,p2,p2,p3,p3,p137,p1038141527,True.intro⟩ (by decide +kernel)

theorem p10240228040417 : Nat.Prime 10240228040417 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,11,1621,17946673])
    ⟨p2,p2,p2,p2,p2,p11,p1621,p17946673,True.intro⟩ (by decide +kernel)

theorem p10240228311923 : Nat.Prime 10240228311923 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,19,47,907,903073])
    ⟨p2,p7,p19,p47,p907,p903073,True.intro⟩ (by decide +kernel)

theorem p10240228968659 : Nat.Prime 10240228968659 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,79,7321,680987])
    ⟨p2,p13,p79,p7321,p680987,True.intro⟩ (by decide +kernel)

theorem p10240229632229 : Nat.Prime 10240229632229 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,191,110563,121229])
    ⟨p2,p2,p191,p110563,p121229,True.intro⟩ (by decide +kernel)

theorem p10240229771477 : Nat.Prime 10240229771477 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5279,484951211])
    ⟨p2,p2,p5279,p484951211,True.intro⟩ (by decide +kernel)

theorem p10240230118133 : Nat.Prime 10240230118133 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,47,191,1949,20903])
    ⟨p2,p2,p7,p47,p191,p1949,p20903,True.intro⟩ (by decide +kernel)

theorem p10240231146583 : Nat.Prime 10240231146583 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,1706705191097])
    ⟨p2,p3,p1706705191097,True.intro⟩ (by decide +kernel)

theorem p10240231146599 : Nat.Prime 10240231146599 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,43,119072455193])
    ⟨p2,p43,p119072455193,True.intro⟩ (by decide +kernel)

theorem p10240231146863 : Nat.Prime 10240231146863 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,113,45310757287])
    ⟨p2,p113,p45310757287,True.intro⟩ (by decide +kernel)

theorem p10240231200439 : Nat.Prime 10240231200439 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,40853,41776741])
    ⟨p2,p3,p40853,p41776741,True.intro⟩ (by decide +kernel)

theorem p10240231288279 : Nat.Prime 10240231288279 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,62299,27395387])
    ⟨p2,p3,p62299,p27395387,True.intro⟩ (by decide +kernel)

theorem p10240231678531 : Nat.Prime 10240231678531 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,7,7,33409,208511])
    ⟨p2,p3,p5,p7,p7,p33409,p208511,True.intro⟩ (by decide +kernel)

theorem p10240232235829 : Nat.Prime 10240232235829 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,3,7,121907526617])
    ⟨p2,p2,p3,p7,p121907526617,True.intro⟩ (by decide +kernel)

theorem p10240232251943 : Nat.Prime 10240232251943 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,11,1163,57175421])
    ⟨p2,p7,p11,p1163,p57175421,True.intro⟩ (by decide +kernel)

theorem p10240232258941 : Nat.Prime 10240232258941 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,641,266256689])
    ⟨p2,p2,p3,p5,p641,p266256689,True.intro⟩ (by decide +kernel)

theorem p10240232320169 : Nat.Prime 10240232320169 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280029040021])
    ⟨p2,p2,p2,p1280029040021,True.intro⟩ (by decide +kernel)

theorem p10240232438203 : Nat.Prime 10240232438203 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,13,161047,815197])
    ⟨p2,p3,p13,p161047,p815197,True.intro⟩ (by decide +kernel)

theorem p10240232438999 : Nat.Prime 10240232438999 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,5120116219499])
    ⟨p2,p5120116219499,True.intro⟩ (by decide +kernel)

theorem p10240232492881 : Nat.Prime 10240232492881 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,2,3,3,5,13,1094041933])
    ⟨p2,p2,p2,p2,p3,p3,p5,p13,p1094041933,True.intro⟩ (by decide +kernel)

theorem p10240232514037 : Nat.Prime 10240232514037 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,3,7,191,638259319])
    ⟨p2,p2,p3,p7,p191,p638259319,True.intro⟩ (by decide +kernel)

theorem p10240232521373 : Nat.Prime 10240232521373 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,19,19248557371])
    ⟨p2,p2,p7,p19,p19248557371,True.intro⟩ (by decide +kernel)

theorem p10240232810671 : Nat.Prime 10240232810671 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,29,41,73,101,12979])
    ⟨p2,p3,p3,p5,p29,p41,p73,p101,p12979,True.intro⟩ (by decide +kernel)

theorem p10240232899121 : Nat.Prime 10240232899121 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,7,7,29,31,2905789])
    ⟨p2,p2,p2,p2,p5,p7,p7,p29,p31,p2905789,True.intro⟩ (by decide +kernel)

theorem p10240232952793 : Nat.Prime 10240232952793 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,2,2,3,426676373033])
    ⟨p2,p2,p2,p3,p426676373033,True.intro⟩ (by decide +kernel)

theorem p10240232953207 : Nat.Prime 10240232953207 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706705492201])
    ⟨p2,p3,p1706705492201,True.intro⟩ (by decide +kernel)

theorem p10240232974523 : Nat.Prime 10240232974523 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,19,35171,7661989])
    ⟨p2,p19,p35171,p7661989,True.intro⟩ (by decide +kernel)

theorem p10240233094321 : Nat.Prime 10240233094321 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,5,23,1855114691])
    ⟨p2,p2,p2,p2,p3,p5,p23,p1855114691,True.intro⟩ (by decide +kernel)

theorem p10240233094909 : Nat.Prime 10240233094909 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,3,3,3,67,1415178703])
    ⟨p2,p2,p3,p3,p3,p67,p1415178703,True.intro⟩ (by decide +kernel)

theorem p10240233094919 : Nat.Prime 10240233094919 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,23,269,827560457])
    ⟨p2,p23,p269,p827560457,True.intro⟩ (by decide +kernel)

theorem p10240233094921 : Nat.Prime 10240233094921 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,5,283,557,541361])
    ⟨p2,p2,p2,p3,p5,p283,p557,p541361,True.intro⟩ (by decide +kernel)

theorem p10240233094937 : Nat.Prime 10240233094937 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,13,2971,33141629])
    ⟨p2,p2,p2,p13,p2971,p33141629,True.intro⟩ (by decide +kernel)

theorem p10240233094981 : Nat.Prime 10240233094981 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,3,5,7,89,3271,27917])
    ⟨p2,p2,p3,p3,p5,p7,p89,p3271,p27917,True.intro⟩ (by decide +kernel)

theorem p10240233095161 : Nat.Prime 10240233095161 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,5,29,487,2014097])
    ⟨p2,p2,p2,p3,p3,p5,p29,p487,p2014097,True.intro⟩ (by decide +kernel)

theorem p10240233095293 : Nat.Prime 10240233095293 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,41,1601,13000301])
    ⟨p2,p2,p3,p41,p1601,p13000301,True.intro⟩ (by decide +kernel)

theorem p10240233097511 : Nat.Prime 10240233097511 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,13,101,379,2057813])
    ⟨p2,p5,p13,p101,p379,p2057813,True.intro⟩ (by decide +kernel)

theorem p10240233105731 : Nat.Prime 10240233105731 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,79,661,1429,13723])
    ⟨p2,p5,p79,p661,p1429,p13723,True.intro⟩ (by decide +kernel)

theorem p10240233141289 : Nat.Prime 10240233141289 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,426676380887])
    ⟨p2,p2,p2,p3,p426676380887,True.intro⟩ (by decide +kernel)

theorem p10240233157139 : Nat.Prime 10240233157139 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,235241,21765409])
    ⟨p2,p235241,p21765409,True.intro⟩ (by decide +kernel)

theorem p10240233169721 : Nat.Prime 10240233169721 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,5,79,3240580117])
    ⟨p2,p2,p2,p5,p79,p3240580117,True.intro⟩ (by decide +kernel)

theorem p10240233216233 : Nat.Prime 10240233216233 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,163,331,23724893])
    ⟨p2,p2,p2,p163,p331,p23724893,True.intro⟩ (by decide +kernel)

theorem p10240233412727 : Nat.Prime 10240233412727 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120116706363])
    ⟨p2,p5120116706363,True.intro⟩ (by decide +kernel)

theorem p10240233466999 : Nat.Prime 10240233466999 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,29,41,107,13415071])
    ⟨p2,p3,p29,p41,p107,p13415071,True.intro⟩ (by decide +kernel)

theorem p10240233467029 : Nat.Prime 10240233467029 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,349,419,1871,3119])
    ⟨p2,p2,p3,p349,p419,p1871,p3119,True.intro⟩ (by decide +kernel)

theorem p10240233492661 : Nat.Prime 10240233492661 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,5,1361,125400851])
    ⟨p2,p2,p3,p5,p1361,p125400851,True.intro⟩ (by decide +kernel)

theorem p10240233602393 : Nat.Prime 10240233602393 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,424091,3018289])
    ⟨p2,p2,p2,p424091,p3018289,True.intro⟩ (by decide +kernel)

theorem p10240234123387 : Nat.Prime 10240234123387 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,23,169987,436531])
    ⟨p2,p3,p23,p169987,p436531,True.intro⟩ (by decide +kernel)

theorem p10240234298989 : Nat.Prime 10240234298989 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,293,2912467093])
    ⟨p2,p2,p3,p293,p2912467093,True.intro⟩ (by decide +kernel)

theorem p10240234299077 : Nat.Prime 10240234299077 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,179,23773,601607])
    ⟨p2,p2,p179,p23773,p601607,True.intro⟩ (by decide +kernel)

theorem p10240234299089 : Nat.Prime 10240234299089 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,19,401,84002447])
    ⟨p2,p2,p2,p2,p19,p401,p84002447,True.intro⟩ (by decide +kernel)

theorem p10240234302091 : Nat.Prime 10240234302091 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,13,19,1237,1117177])
    ⟨p2,p3,p5,p13,p19,p1237,p1117177,True.intro⟩ (by decide +kernel)

theorem p10240234306901 : Nat.Prime 10240234306901 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,13,5521,1426753])
    ⟨p2,p2,p5,p5,p13,p5521,p1426753,True.intro⟩ (by decide +kernel)

theorem p10240234353353 : Nat.Prime 10240234353353 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,19,2239,30089309])
    ⟨p2,p2,p2,p19,p2239,p30089309,True.intro⟩ (by decide +kernel)

theorem p10240234550009 : Nat.Prime 10240234550009 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,79,16202902769])
    ⟨p2,p2,p2,p79,p16202902769,True.intro⟩ (by decide +kernel)

theorem p10240234667077 : Nat.Prime 10240234667077 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,29,89,449,736367])
    ⟨p2,p2,p3,p29,p89,p449,p736367,True.intro⟩ (by decide +kernel)

theorem p10240234669627 : Nat.Prime 10240234669627 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,13,13,19,531518461])
    ⟨p2,p3,p13,p13,p19,p531518461,True.intro⟩ (by decide +kernel)

theorem p10240234671119 : Nat.Prime 10240234671119 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,379,13509544421])
    ⟨p2,p379,p13509544421,True.intro⟩ (by decide +kernel)

theorem p10240234671181 : Nat.Prime 10240234671181 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,1723,2339,42349])
    ⟨p2,p2,p3,p5,p1723,p2339,p42349,True.intro⟩ (by decide +kernel)

theorem p10240234671311 : Nat.Prime 10240234671311 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,7,29,149,33855373])
    ⟨p2,p5,p7,p29,p149,p33855373,True.intro⟩ (by decide +kernel)

theorem p10240234672753 : Nat.Prime 10240234672753 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,3,7,17,17,97,362393])
    ⟨p2,p2,p2,p2,p3,p3,p7,p17,p17,p97,p362393,True.intro⟩ (by decide +kernel)

theorem p10240234674973 : Nat.Prime 10240234674973 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,23,37102299547])
    ⟨p2,p2,p3,p23,p37102299547,True.intro⟩ (by decide +kernel)

theorem p10240234682107 : Nat.Prime 10240234682107 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,11,13,10459,1141123])
    ⟨p2,p3,p11,p13,p10459,p1141123,True.intro⟩ (by decide +kernel)

theorem p10240234717393 : Nat.Prime 10240234717393 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,3,3,3,19,281,293,5051])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p19,p281,p293,p5051,True.intro⟩ (by decide +kernel)

theorem p10240234720561 : Nat.Prime 10240234720561 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,3,5,13,47,2707,8599])
    ⟨p2,p2,p2,p2,p3,p3,p5,p13,p47,p2707,p8599,True.intro⟩ (by decide +kernel)

theorem p10240234988891 : Nat.Prime 10240234988891 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,1024023498889])
    ⟨p2,p5,p1024023498889,True.intro⟩ (by decide +kernel)

theorem p10240235043113 : Nat.Prime 10240235043113 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,349,3667705961])
    ⟨p2,p2,p2,p349,p3667705961,True.intro⟩ (by decide +kernel)

theorem p10240235060971 : Nat.Prime 10240235060971 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,3,5,341341168699])
    ⟨p2,p3,p5,p341341168699,True.intro⟩ (by decide +kernel)

theorem p10240235071901 : Nat.Prime 10240235071901 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,4993,20509183])
    ⟨p2,p2,p5,p5,p4993,p20509183,True.intro⟩ (by decide +kernel)

theorem p10240235448929 : Nat.Prime 10240235448929 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,223,1435010573])
    ⟨p2,p2,p2,p2,p2,p223,p1435010573,True.intro⟩ (by decide +kernel)

theorem p10240235503369 : Nat.Prime 10240235503369 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,3,13,31,419,2526851])
    ⟨p2,p2,p2,p3,p13,p31,p419,p2526851,True.intro⟩ (by decide +kernel)

theorem p10240235510689 : Nat.Prime 10240235510689 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,3,3,28229,1259569])
    ⟨p2,p2,p2,p2,p2,p3,p3,p28229,p1259569,True.intro⟩ (by decide +kernel)

theorem p10240235642321 : Nat.Prime 10240235642321 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,83,1542204163])
    ⟨p2,p2,p2,p2,p5,p83,p1542204163,True.intro⟩ (by decide +kernel)

theorem p10240235644729 : Nat.Prime 10240235644729 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,31,13763757587])
    ⟨p2,p2,p2,p3,p31,p13763757587,True.intro⟩ (by decide +kernel)

theorem p10240235645363 : Nat.Prime 10240235645363 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,29,176555786989])
    ⟨p2,p29,p176555786989,True.intro⟩ (by decide +kernel)

theorem p10240235645777 : Nat.Prime 10240235645777 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,96587,6626303])
    ⟨p2,p2,p2,p2,p96587,p6626303,True.intro⟩ (by decide +kernel)

theorem p10240235647913 : Nat.Prime 10240235647913 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,883,1449636983])
    ⟨p2,p2,p2,p883,p1449636983,True.intro⟩ (by decide +kernel)

theorem p10240235648329 : Nat.Prime 10240235648329 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,7,103,591784307])
    ⟨p2,p2,p2,p3,p7,p103,p591784307,True.intro⟩ (by decide +kernel)

theorem p10240235699627 : Nat.Prime 10240235699627 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120117849813])
    ⟨p2,p5120117849813,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
