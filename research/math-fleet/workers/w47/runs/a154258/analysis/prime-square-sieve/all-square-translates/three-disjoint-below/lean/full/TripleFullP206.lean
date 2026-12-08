import AllSquareTriples
import TripleFullP000
import TripleFullP004
import TripleFullP006
import TripleFullP123
import TripleFullP100
import TripleFullP026
import TripleFullP099
import TripleFullP002
import TripleFullP012
import TripleFullP142
import TripleFullP069
import TripleFullP078
import TripleFullP001
import TripleFullP065
import TripleFullP140
import TripleFullP096
import TripleFullP132
import TripleFullP028
import TripleFullP127
import TripleFullP059
import TripleFullP138
import TripleFullP025
import TripleFullP136
import TripleFullP058
import TripleFullP102
import TripleFullP015
import TripleFullP104
import TripleFullP115
import TripleFullP095
import TripleFullP005
import TripleFullP111
import TripleFullP121
import TripleFullP103
import TripleFullP120
import TripleFullP124
import TripleFullP029
import TripleFullP048
import TripleFullP003
import TripleFullP128
import TripleFullP049
import TripleFullP125
import TripleFullP085
import TripleFullP135
import TripleFullP129
import TripleFullP017
import TripleFullP098
import TripleFullP008
import TripleFullP010
import TripleFullP027
import TripleFullP113
import TripleFullP088
import TripleFullP034
import TripleFullP036
import TripleFullP087
import TripleFullP020
import TripleFullP024
import TripleFullP009
import TripleFullP011
import TripleFullP007
import TripleFullP040
import TripleFullP072
import TripleFullP075
import TripleFullP083
import TripleFullP108
import TripleFullP091
import TripleFullP082
import TripleFullP130
import TripleFullP064
import TripleFullP062
import TripleFullP090
import TripleFullP050
import TripleFullP073
import TripleFullP054
import TripleFullP133
import TripleFullP016
import TripleFullP131
import TripleFullP118

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240513535701 : Nat.Prime 10240513535701 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,5,5,7,37,3169,4621])
    ⟨p2,p2,p3,p3,p3,p5,p5,p7,p37,p3169,p4621,True.intro⟩ (by decide +kernel)

theorem p10240513536091 : Nat.Prime 10240513536091 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,53,6440574551])
    ⟨p2,p3,p5,p53,p6440574551,True.intro⟩ (by decide +kernel)

theorem p10240513590007 : Nat.Prime 10240513590007 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,7,19,67,63844397])
    ⟨p2,p3,p3,p7,p19,p67,p63844397,True.intro⟩ (by decide +kernel)

theorem p10240513590067 : Nat.Prime 10240513590067 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,33811,50479201])
    ⟨p2,p3,p33811,p50479201,True.intro⟩ (by decide +kernel)

theorem p10240513624541 : Nat.Prime 10240513624541 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,181,199,1367,10399])
    ⟨p2,p2,p5,p181,p199,p1367,p10399,True.intro⟩ (by decide +kernel)

theorem p10240513669943 : Nat.Prime 10240513669943 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120256834971])
    ⟨p2,p5120256834971,True.intro⟩ (by decide +kernel)

theorem p10240513677403 : Nat.Prime 10240513677403 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,229,7453066723])
    ⟨p2,p3,p229,p7453066723,True.intro⟩ (by decide +kernel)

theorem p10240513677677 : Nat.Prime 10240513677677 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,1050713,2436563])
    ⟨p2,p2,p1050713,p2436563,True.intro⟩ (by decide +kernel)

theorem p10240513677841 : Nat.Prime 10240513677841 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,5,17,43,233,479,523])
    ⟨p2,p2,p2,p2,p3,p5,p17,p43,p233,p479,p523,True.intro⟩ (by decide +kernel)

theorem p10240513677847 : Nat.Prime 10240513677847 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,433,1789,734431])
    ⟨p2,p3,p3,p433,p1789,p734431,True.intro⟩ (by decide +kernel)

theorem p10240513677907 : Nat.Prime 10240513677907 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706752279651])
    ⟨p2,p3,p1706752279651,True.intro⟩ (by decide +kernel)

theorem p10240513692529 : Nat.Prime 10240513692529 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,7,17,61,29390279])
    ⟨p2,p2,p2,p2,p3,p7,p17,p61,p29390279,True.intro⟩ (by decide +kernel)

theorem p10240513819993 : Nat.Prime 10240513819993 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,3,23,6183885157])
    ⟨p2,p2,p2,p3,p3,p23,p6183885157,True.intro⟩ (by decide +kernel)

theorem p10240513907839 : Nat.Prime 10240513907839 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,3,19,89829069367])
    ⟨p2,p3,p19,p89829069367,True.intro⟩ (by decide +kernel)

theorem p10240513928461 : Nat.Prime 10240513928461 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,5,23,967,2557967])
    ⟨p2,p2,p3,p3,p5,p23,p967,p2557967,True.intro⟩ (by decide +kernel)

theorem p10240514050003 : Nat.Prime 10240514050003 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,29,89,89,199,37337])
    ⟨p2,p3,p29,p89,p89,p199,p37337,True.intro⟩ (by decide +kernel)

theorem p10240514050087 : Nat.Prime 10240514050087 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,31,18352175717])
    ⟨p2,p3,p3,p31,p18352175717,True.intro⟩ (by decide +kernel)

theorem p10240514251259 : Nat.Prime 10240514251259 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,353,34213,423961])
    ⟨p2,p353,p34213,p423961,True.intro⟩ (by decide +kernel)

theorem p10240514273149 : Nat.Prime 10240514273149 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853376189429])
    ⟨p2,p2,p3,p853376189429,True.intro⟩ (by decide +kernel)

theorem p10240514278961 : Nat.Prime 10240514278961 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,7,17,73,491,30011])
    ⟨p2,p2,p2,p2,p5,p7,p17,p73,p491,p30011,True.intro⟩ (by decide +kernel)

theorem p10240514279071 : Nat.Prime 10240514279071 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,341350475969])
    ⟨p2,p3,p5,p341350475969,True.intro⟩ (by decide +kernel)

theorem p10240514279689 : Nat.Prime 10240514279689 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,7,11,41,367,368273])
    ⟨p2,p2,p2,p3,p7,p11,p41,p367,p368273,True.intro⟩ (by decide +kernel)

theorem p10240514282443 : Nat.Prime 10240514282443 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,19,1013,88676281])
    ⟨p2,p3,p19,p1013,p88676281,True.intro⟩ (by decide +kernel)

theorem p10240514290627 : Nat.Prime 10240514290627 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706752381771])
    ⟨p2,p3,p1706752381771,True.intro⟩ (by decide +kernel)

theorem p10240514420887 : Nat.Prime 10240514420887 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,127,307,1031,14153])
    ⟨p2,p3,p3,p127,p307,p1031,p14153,True.intro⟩ (by decide +kernel)

theorem p10240514476327 : Nat.Prime 10240514476327 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,3,3,3,181,116414461])
    ⟨p2,p3,p3,p3,p3,p3,p181,p116414461,True.intro⟩ (by decide +kernel)

theorem p10240514881543 : Nat.Prime 10240514881543 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,11,17,1014113179])
    ⟨p2,p3,p3,p3,p11,p17,p1014113179,True.intro⟩ (by decide +kernel)

theorem p10240514881823 : Nat.Prime 10240514881823 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,199,977,26335657])
    ⟨p2,p199,p977,p26335657,True.intro⟩ (by decide +kernel)

theorem p10240514881999 : Nat.Prime 10240514881999 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3637,469274809])
    ⟨p2,p3,p3637,p469274809,True.intro⟩ (by decide +kernel)

theorem p10240514900071 : Nat.Prime 10240514900071 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,7,13,3751104359])
    ⟨p2,p3,p5,p7,p13,p3751104359,True.intro⟩ (by decide +kernel)

theorem p10240514902511 : Nat.Prime 10240514902511 :=
  prime_packet (g:=22) (width:=45) (qs:=[2,5,23,463,96164099])
    ⟨p2,p5,p23,p463,p96164099,True.intro⟩ (by decide +kernel)

theorem p10240514911787 : Nat.Prime 10240514911787 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,1427,3588127159])
    ⟨p2,p1427,p3588127159,True.intro⟩ (by decide +kernel)

theorem p10240514935831 : Nat.Prime 10240514935831 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,61,71,26271877])
    ⟨p2,p3,p3,p5,p61,p71,p26271877,True.intro⟩ (by decide +kernel)

theorem p10240514939297 : Nat.Prime 10240514939297 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,41,7805270533])
    ⟨p2,p2,p2,p2,p2,p41,p7805270533,True.intro⟩ (by decide +kernel)

theorem p10240515004523 : Nat.Prime 10240515004523 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,2683,4217,41141])
    ⟨p2,p11,p2683,p4217,p41141,True.intro⟩ (by decide +kernel)

theorem p10240515023671 : Nat.Prime 10240515023671 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,5,19,61,181,180799])
    ⟨p2,p3,p3,p3,p5,p19,p61,p181,p180799,True.intro⟩ (by decide +kernel)

theorem p10240515024713 : Nat.Prime 10240515024713 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,2111,86625457])
    ⟨p2,p2,p2,p7,p2111,p86625457,True.intro⟩ (by decide +kernel)

theorem p10240515078841 : Nat.Prime 10240515078841 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,5,28445875219])
    ⟨p2,p2,p2,p3,p3,p5,p28445875219,True.intro⟩ (by decide +kernel)

theorem p10240515111577 : Nat.Prime 10240515111577 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,29,67,1151,190793])
    ⟨p2,p2,p2,p3,p29,p67,p1151,p190793,True.intro⟩ (by decide +kernel)

theorem p10240515233957 : Nat.Prime 10240515233957 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,29,12611471963])
    ⟨p2,p2,p7,p29,p12611471963,True.intro⟩ (by decide +kernel)

theorem p10240515236381 : Nat.Prime 10240515236381 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,5,11,13,523,6846271])
    ⟨p2,p2,p5,p11,p13,p523,p6846271,True.intro⟩ (by decide +kernel)

theorem p10240515247343 : Nat.Prime 10240515247343 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,193,26529832247])
    ⟨p2,p193,p26529832247,True.intro⟩ (by decide +kernel)

theorem p10240515251063 : Nat.Prime 10240515251063 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,19,269487243449])
    ⟨p2,p19,p269487243449,True.intro⟩ (by decide +kernel)

theorem p10240515253097 : Nat.Prime 10240515253097 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,29,44140151953])
    ⟨p2,p2,p2,p29,p44140151953,True.intro⟩ (by decide +kernel)

theorem p10240515254171 : Nat.Prime 10240515254171 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,157,6522621181])
    ⟨p2,p5,p157,p6522621181,True.intro⟩ (by decide +kernel)

theorem p10240515254251 : Nat.Prime 10240515254251 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,3,5,5,5,17,31,61,15731])
    ⟨p2,p3,p3,p3,p3,p5,p5,p5,p17,p31,p61,p15731,True.intro⟩ (by decide +kernel)

theorem p10240515271769 : Nat.Prime 10240515271769 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,79,401,40407349])
    ⟨p2,p2,p2,p79,p401,p40407349,True.intro⟩ (by decide +kernel)

theorem p10240515274819 : Nat.Prime 10240515274819 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1597,1068724199])
    ⟨p2,p3,p1597,p1068724199,True.intro⟩ (by decide +kernel)

theorem p10240515321187 : Nat.Prime 10240515321187 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5903,8273,34949])
    ⟨p2,p3,p5903,p8273,p34949,True.intro⟩ (by decide +kernel)

theorem p10240515396191 : Nat.Prime 10240515396191 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,1597,641234527])
    ⟨p2,p5,p1597,p641234527,True.intro⟩ (by decide +kernel)

theorem p10240515416507 : Nat.Prime 10240515416507 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,10303,496967651])
    ⟨p2,p10303,p496967651,True.intro⟩ (by decide +kernel)

theorem p10240515488233 : Nat.Prime 10240515488233 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,3,4957,9564211])
    ⟨p2,p2,p2,p3,p3,p3,p4957,p9564211,True.intro⟩ (by decide +kernel)

theorem p10240515711007 : Nat.Prime 10240515711007 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,17,23,29,349,61613])
    ⟨p2,p3,p7,p17,p23,p29,p349,p61613,True.intro⟩ (by decide +kernel)

theorem p10240515737839 : Nat.Prime 10240515737839 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,71443,7963237])
    ⟨p2,p3,p3,p71443,p7963237,True.intro⟩ (by decide +kernel)

theorem p10240515856127 : Nat.Prime 10240515856127 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,199,487,1597,33083])
    ⟨p2,p199,p487,p1597,p33083,True.intro⟩ (by decide +kernel)

theorem p10240515856321 : Nat.Prime 10240515856321 :=
  prime_packet (g:=37) (width:=45) (qs:=[2,2,2,2,2,2,3,5,23,61,367,20717])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p23,p61,p367,p20717,True.intro⟩ (by decide +kernel)

theorem p10240515856957 : Nat.Prime 10240515856957 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,11,251,1583,27893])
    ⟨p2,p2,p3,p7,p11,p251,p1583,p27893,True.intro⟩ (by decide +kernel)

theorem p10240515857773 : Nat.Prime 10240515857773 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,4651,6997,8741])
    ⟨p2,p2,p3,p3,p4651,p6997,p8741,True.intro⟩ (by decide +kernel)

theorem p10240515864827 : Nat.Prime 10240515864827 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,31,113,112436767])
    ⟨p2,p13,p31,p113,p112436767,True.intro⟩ (by decide +kernel)

theorem p10240515867073 : Nat.Prime 10240515867073 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,2,3,5059,10542799])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5059,p10542799,True.intro⟩ (by decide +kernel)

theorem p10240515882017 : Nat.Prime 10240515882017 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,7,349,3203,40897])
    ⟨p2,p2,p2,p2,p2,p7,p349,p3203,p40897,True.intro⟩ (by decide +kernel)

theorem p10240515882161 : Nat.Prime 10240515882161 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,93503,1369009])
    ⟨p2,p2,p2,p2,p5,p93503,p1369009,True.intro⟩ (by decide +kernel)

theorem p10240515884789 : Nat.Prime 10240515884789 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,19,19249090009])
    ⟨p2,p2,p7,p19,p19249090009,True.intro⟩ (by decide +kernel)

theorem p10240515910441 : Nat.Prime 10240515910441 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,5,28445877529])
    ⟨p2,p2,p2,p3,p3,p5,p28445877529,True.intro⟩ (by decide +kernel)

theorem p10240515930571 : Nat.Prime 10240515930571 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,341350531019])
    ⟨p2,p3,p5,p341350531019,True.intro⟩ (by decide +kernel)

theorem p10240515931097 : Nat.Prime 10240515931097 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,73,877,1817677])
    ⟨p2,p2,p2,p11,p73,p877,p1817677,True.intro⟩ (by decide +kernel)

theorem p10240515952057 : Nat.Prime 10240515952057 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,3,13,59,9239,20071])
    ⟨p2,p2,p2,p3,p3,p13,p59,p9239,p20071,True.intro⟩ (by decide +kernel)

theorem p10240515969679 : Nat.Prime 10240515969679 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,17,6637,5042299])
    ⟨p2,p3,p3,p17,p6637,p5042299,True.intro⟩ (by decide +kernel)

theorem p10240515976727 : Nat.Prime 10240515976727 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,7,401,260586187])
    ⟨p2,p7,p7,p401,p260586187,True.intro⟩ (by decide +kernel)

theorem p10240515977981 : Nat.Prime 10240515977981 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,29,139,127022029])
    ⟨p2,p2,p5,p29,p139,p127022029,True.intro⟩ (by decide +kernel)

theorem p10240515985463 : Nat.Prime 10240515985463 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,29,25222945777])
    ⟨p2,p7,p29,p25222945777,True.intro⟩ (by decide +kernel)

theorem p10240515998137 : Nat.Prime 10240515998137 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,17,211,39651349])
    ⟨p2,p2,p2,p3,p3,p17,p211,p39651349,True.intro⟩ (by decide +kernel)

theorem p10240515998747 : Nat.Prime 10240515998747 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,11,31,89,15337507])
    ⟨p2,p11,p11,p31,p89,p15337507,True.intro⟩ (by decide +kernel)

theorem p10240515998891 : Nat.Prime 10240515998891 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,83,2749,4488167])
    ⟨p2,p5,p83,p2749,p4488167,True.intro⟩ (by decide +kernel)

theorem p10240516004669 : Nat.Prime 10240516004669 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,139,18418194253])
    ⟨p2,p2,p139,p18418194253,True.intro⟩ (by decide +kernel)

theorem p10240516052563 : Nat.Prime 10240516052563 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,31,55056537917])
    ⟨p2,p3,p31,p55056537917,True.intro⟩ (by decide +kernel)

theorem p10240516073251 : Nat.Prime 10240516073251 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,5,5,71,101,634687])
    ⟨p2,p3,p3,p5,p5,p5,p71,p101,p634687,True.intro⟩ (by decide +kernel)

theorem p10240516095031 : Nat.Prime 10240516095031 :=
  prime_packet (g:=12) (width:=45) (qs:=[2,3,3,3,3,5,13,10627,91513])
    ⟨p2,p3,p3,p3,p3,p5,p13,p10627,p91513,True.intro⟩ (by decide +kernel)

theorem p10240516119653 : Nat.Prime 10240516119653 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,7,13,17,39503,41893])
    ⟨p2,p2,p7,p13,p17,p39503,p41893,True.intro⟩ (by decide +kernel)

theorem p10240516122701 : Nat.Prime 10240516122701 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,102405161227])
    ⟨p2,p2,p5,p5,p102405161227,True.intro⟩ (by decide +kernel)

theorem p10240516173611 : Nat.Prime 10240516173611 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,17,953,63209161])
    ⟨p2,p5,p17,p953,p63209161,True.intro⟩ (by decide +kernel)

theorem p10240516173961 : Nat.Prime 10240516173961 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,5,229,124217809])
    ⟨p2,p2,p2,p3,p3,p5,p229,p124217809,True.intro⟩ (by decide +kernel)

theorem p10240516181897 : Nat.Prime 10240516181897 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,7,11,13,2459,520043])
    ⟨p2,p2,p2,p7,p11,p13,p2459,p520043,True.intro⟩ (by decide +kernel)

theorem p10240516194691 : Nat.Prime 10240516194691 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,17,1597,12573227])
    ⟨p2,p3,p5,p17,p1597,p12573227,True.intro⟩ (by decide +kernel)

theorem p10240516217683 : Nat.Prime 10240516217683 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,37,127,601,201451])
    ⟨p2,p3,p3,p37,p127,p601,p201451,True.intro⟩ (by decide +kernel)

theorem p10240516227121 : Nat.Prime 10240516227121 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,5,89,313,1531709])
    ⟨p2,p2,p2,p2,p3,p5,p89,p313,p1531709,True.intro⟩ (by decide +kernel)

theorem p10240516228339 : Nat.Prime 10240516228339 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,11,37,5107,273709])
    ⟨p2,p3,p3,p11,p37,p5107,p273709,True.intro⟩ (by decide +kernel)

theorem p10240516229849 : Nat.Prime 10240516229849 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,139,199,46276871])
    ⟨p2,p2,p2,p139,p199,p46276871,True.intro⟩ (by decide +kernel)

theorem p10240516235017 : Nat.Prime 10240516235017 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,142229392153])
    ⟨p2,p2,p2,p3,p3,p142229392153,True.intro⟩ (by decide +kernel)

theorem p10240516235449 : Nat.Prime 10240516235449 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,142229392159])
    ⟨p2,p2,p2,p3,p3,p142229392159,True.intro⟩ (by decide +kernel)

theorem p10240516238753 : Nat.Prime 10240516238753 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2789,2789,41141])
    ⟨p2,p2,p2,p2,p2,p2789,p2789,p41141,True.intro⟩ (by decide +kernel)

theorem p10240516247833 : Nat.Prime 10240516247833 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,13,17,643571911])
    ⟨p2,p2,p2,p3,p3,p13,p17,p643571911,True.intro⟩ (by decide +kernel)

theorem p10240516248979 : Nat.Prime 10240516248979 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,31,1787,2069,14891])
    ⟨p2,p3,p31,p1787,p2069,p14891,True.intro⟩ (by decide +kernel)

theorem p10240516248997 : Nat.Prime 10240516248997 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,77579668553])
    ⟨p2,p2,p3,p11,p77579668553,True.intro⟩ (by decide +kernel)

theorem p10240516250521 : Nat.Prime 10240516250521 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,5,85337635421])
    ⟨p2,p2,p2,p3,p5,p85337635421,True.intro⟩ (by decide +kernel)

theorem p10240516252013 : Nat.Prime 10240516252013 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,23,59,1886609479])
    ⟨p2,p2,p23,p59,p1886609479,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
