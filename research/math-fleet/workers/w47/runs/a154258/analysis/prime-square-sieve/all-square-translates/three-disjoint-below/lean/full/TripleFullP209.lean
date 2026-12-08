import AllSquareTriples
import TripleFullP000
import TripleFullP020
import TripleFullP085
import TripleFullP134
import TripleFullP119
import TripleFullP004
import TripleFullP088
import TripleFullP001
import TripleFullP110
import TripleFullP115
import TripleFullP113
import TripleFullP016
import TripleFullP079
import TripleFullP137
import TripleFullP067
import TripleFullP064
import TripleFullP129
import TripleFullP132
import TripleFullP005
import TripleFullP107
import TripleFullP036
import TripleFullP052
import TripleFullP069
import TripleFullP003
import TripleFullP106
import TripleFullP019
import TripleFullP044
import TripleFullP141
import TripleFullP124
import TripleFullP114
import TripleFullP133
import TripleFullP002
import TripleFullP083
import TripleFullP120
import TripleFullP108
import TripleFullP087
import TripleFullP099
import TripleFullP116
import TripleFullP075
import TripleFullP086
import TripleFullP071
import TripleFullP121
import TripleFullP117
import TripleFullP025
import TripleFullP070
import TripleFullP080
import TripleFullP093
import TripleFullP037
import TripleFullP136
import TripleFullP109
import TripleFullP138
import TripleFullP142
import TripleFullP104
import TripleFullP097
import TripleFullP101
import TripleFullP126
import TripleFullP013
import TripleFullP033
import TripleFullP008
import TripleFullP051
import TripleFullP095
import TripleFullP014
import TripleFullP039
import TripleFullP074
import TripleFullP006
import TripleFullP076
import TripleFullP011
import TripleFullP112
import TripleFullP041
import TripleFullP140
import TripleFullP024
import TripleFullP027
import TripleFullP054
import TripleFullP128
import TripleFullP045
import TripleFullP135
import TripleFullP066

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240518034829 : Nat.Prime 10240518034829 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,20441,6591833])
    ⟨p2,p2,p19,p20441,p6591833,True.intro⟩ (by decide +kernel)

theorem p10240518034897 : Nat.Prime 10240518034897 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,213344125727])
    ⟨p2,p2,p2,p2,p3,p213344125727,True.intro⟩ (by decide +kernel)

theorem p10240518037033 : Nat.Prime 10240518037033 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,3,19,2495252933])
    ⟨p2,p2,p2,p3,p3,p3,p19,p2495252933,True.intro⟩ (by decide +kernel)

theorem p10240518042361 : Nat.Prime 10240518042361 :=
  prime_packet (g:=33) (width:=45) (qs:=[2,2,2,3,3,5,2897,9819083])
    ⟨p2,p2,p2,p3,p3,p5,p2897,p9819083,True.intro⟩ (by decide +kernel)

theorem p10240518052087 : Nat.Prime 10240518052087 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,643,379194181])
    ⟨p2,p3,p7,p643,p379194181,True.intro⟩ (by decide +kernel)

theorem p10240518052181 : Nat.Prime 10240518052181 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,13,41,960648973])
    ⟨p2,p2,p5,p13,p41,p960648973,True.intro⟩ (by decide +kernel)

theorem p10240518053603 : Nat.Prime 10240518053603 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,222619957687])
    ⟨p2,p23,p222619957687,True.intro⟩ (by decide +kernel)

theorem p10240518055129 : Nat.Prime 10240518055129 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,563,757883219])
    ⟨p2,p2,p2,p3,p563,p757883219,True.intro⟩ (by decide +kernel)

theorem p10240518055247 : Nat.Prime 10240518055247 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,179,2963,9653999])
    ⟨p2,p179,p2963,p9653999,True.intro⟩ (by decide +kernel)

theorem p10240518056129 : Nat.Prime 10240518056129 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,83,277,6959597])
    ⟨p2,p2,p2,p2,p2,p2,p83,p277,p6959597,True.intro⟩ (by decide +kernel)

theorem p10240518063121 : Nat.Prime 10240518063121 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,2,3,5,15331,2783173])
    ⟨p2,p2,p2,p2,p3,p5,p15331,p2783173,True.intro⟩ (by decide +kernel)

theorem p10240518063287 : Nat.Prime 10240518063287 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,731465575949])
    ⟨p2,p7,p731465575949,True.intro⟩ (by decide +kernel)

theorem p10240518064261 : Nat.Prime 10240518064261 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,11,79,227,865217])
    ⟨p2,p2,p3,p5,p11,p79,p227,p865217,True.intro⟩ (by decide +kernel)

theorem p10240518070157 : Nat.Prime 10240518070157 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,11,29,59,211,644669])
    ⟨p2,p2,p11,p29,p59,p211,p644669,True.intro⟩ (by decide +kernel)

theorem p10240518071039 : Nat.Prime 10240518071039 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,113,45312026863])
    ⟨p2,p113,p45312026863,True.intro⟩ (by decide +kernel)

theorem p10240518071183 : Nat.Prime 10240518071183 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,7,104495082359])
    ⟨p2,p7,p7,p104495082359,True.intro⟩ (by decide +kernel)

theorem p10240518080621 : Nat.Prime 10240518080621 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,512025904031])
    ⟨p2,p2,p5,p512025904031,True.intro⟩ (by decide +kernel)

theorem p10240518082129 : Nat.Prime 10240518082129 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,213344126711])
    ⟨p2,p2,p2,p2,p3,p213344126711,True.intro⟩ (by decide +kernel)

theorem p10240518085789 : Nat.Prime 10240518085789 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3989,213932441])
    ⟨p2,p2,p3,p3989,p213932441,True.intro⟩ (by decide +kernel)

theorem p10240518088373 : Nat.Prime 10240518088373 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,13,13,71,283,68539])
    ⟨p2,p2,p11,p13,p13,p71,p283,p68539,True.intro⟩ (by decide +kernel)

theorem p10240518088663 : Nat.Prime 10240518088663 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,499,14323,238801])
    ⟨p2,p3,p499,p14323,p238801,True.intro⟩ (by decide +kernel)

theorem p10240518088753 : Nat.Prime 10240518088753 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,7,41,701,1060427])
    ⟨p2,p2,p2,p2,p3,p7,p41,p701,p1060427,True.intro⟩ (by decide +kernel)

theorem p10240518088771 : Nat.Prime 10240518088771 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,2089,163403831])
    ⟨p2,p3,p5,p2089,p163403831,True.intro⟩ (by decide +kernel)

theorem p10240518088783 : Nat.Prime 10240518088783 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,241,18583,127033])
    ⟨p2,p3,p3,p241,p18583,p127033,True.intro⟩ (by decide +kernel)

theorem p10240518089237 : Nat.Prime 10240518089237 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560129522309])
    ⟨p2,p2,p2560129522309,True.intro⟩ (by decide +kernel)

theorem p10240518089359 : Nat.Prime 10240518089359 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,19,9981011783])
    ⟨p2,p3,p3,p3,p19,p9981011783,True.intro⟩ (by decide +kernel)

theorem p10240518089381 : Nat.Prime 10240518089381 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,643,796307783])
    ⟨p2,p2,p5,p643,p796307783,True.intro⟩ (by decide +kernel)

theorem p10240518089677 : Nat.Prime 10240518089677 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,7,121910929639])
    ⟨p2,p2,p3,p7,p121910929639,True.intro⟩ (by decide +kernel)

theorem p10240518089729 : Nat.Prime 10240518089729 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,2,2,1861,5373727])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p1861,p5373727,True.intro⟩ (by decide +kernel)

theorem p10240518090619 : Nat.Prime 10240518090619 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,193,2947759957])
    ⟨p2,p3,p3,p193,p2947759957,True.intro⟩ (by decide +kernel)

theorem p10240518090763 : Nat.Prime 10240518090763 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,457,414965479])
    ⟨p2,p3,p3,p3,p457,p414965479,True.intro⟩ (by decide +kernel)

theorem p10240518095659 : Nat.Prime 10240518095659 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,2237,254321713])
    ⟨p2,p3,p3,p2237,p254321713,True.intro⟩ (by decide +kernel)

theorem p10240518096751 : Nat.Prime 10240518096751 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,5,5,23,71,8361313])
    ⟨p2,p3,p5,p5,p5,p23,p71,p8361313,True.intro⟩ (by decide +kernel)

theorem p10240518097489 : Nat.Prime 10240518097489 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,2,3,7,617,49396649])
    ⟨p2,p2,p2,p2,p3,p7,p617,p49396649,True.intro⟩ (by decide +kernel)

theorem p10240518100073 : Nat.Prime 10240518100073 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,13,73,1348856441])
    ⟨p2,p2,p2,p13,p73,p1348856441,True.intro⟩ (by decide +kernel)

theorem p10240518109537 : Nat.Prime 10240518109537 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,3,11,13,17,19,19,31,1307])
    ⟨p2,p2,p2,p2,p2,p3,p3,p11,p13,p17,p19,p19,p31,p1307,True.intro⟩ (by decide +kernel)

theorem p10240518110587 : Nat.Prime 10240518110587 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,677,1321,1908443])
    ⟨p2,p3,p677,p1321,p1908443,True.intro⟩ (by decide +kernel)

theorem p10240518113941 : Nat.Prime 10240518113941 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,170675301899])
    ⟨p2,p2,p3,p5,p170675301899,True.intro⟩ (by decide +kernel)

theorem p10240518134131 : Nat.Prime 10240518134131 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,29,1601,7352099])
    ⟨p2,p3,p5,p29,p1601,p7352099,True.intro⟩ (by decide +kernel)

theorem p10240518135079 : Nat.Prime 10240518135079 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,7,11,827,1276307])
    ⟨p2,p3,p3,p7,p7,p11,p827,p1276307,True.intro⟩ (by decide +kernel)

theorem p10240518135131 : Nat.Prime 10240518135131 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,233,4395072161])
    ⟨p2,p5,p233,p4395072161,True.intro⟩ (by decide +kernel)

theorem p10240518138139 : Nat.Prime 10240518138139 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,568917674341])
    ⟨p2,p3,p3,p568917674341,True.intro⟩ (by decide +kernel)

theorem p10240518141883 : Nat.Prime 10240518141883 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,179,443,1024931])
    ⟨p2,p3,p3,p7,p179,p443,p1024931,True.intro⟩ (by decide +kernel)

theorem p10240518142027 : Nat.Prime 10240518142027 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,19,19,1575949237])
    ⟨p2,p3,p3,p19,p19,p1575949237,True.intro⟩ (by decide +kernel)

theorem p10240518142493 : Nat.Prime 10240518142493 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,31333,7427921])
    ⟨p2,p2,p11,p31333,p7427921,True.intro⟩ (by decide +kernel)

theorem p10240518142891 : Nat.Prime 10240518142891 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,7,17,877,1090267])
    ⟨p2,p3,p3,p5,p7,p17,p877,p1090267,True.intro⟩ (by decide +kernel)

theorem p10240518144611 : Nat.Prime 10240518144611 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,13,19,1259,3293057])
    ⟨p2,p5,p13,p19,p1259,p3293057,True.intro⟩ (by decide +kernel)

theorem p10240518149779 : Nat.Prime 10240518149779 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,7,7,19,261892439])
    ⟨p2,p3,p7,p7,p7,p19,p261892439,True.intro⟩ (by decide +kernel)

theorem p10240518151337 : Nat.Prime 10240518151337 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,11,11,19,50617453])
    ⟨p2,p2,p2,p11,p11,p11,p19,p50617453,True.intro⟩ (by decide +kernel)

theorem p10240518155897 : Nat.Prime 10240518155897 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,19,491,19601929])
    ⟨p2,p2,p2,p7,p19,p491,p19601929,True.intro⟩ (by decide +kernel)

theorem p10240518156151 : Nat.Prime 10240518156151 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,5,17,587,6841379])
    ⟨p2,p3,p5,p5,p17,p587,p6841379,True.intro⟩ (by decide +kernel)

theorem p10240518157007 : Nat.Prime 10240518157007 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,79,75521,858217])
    ⟨p2,p79,p75521,p858217,True.intro⟩ (by decide +kernel)

theorem p10240518161191 : Nat.Prime 10240518161191 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,341350605373])
    ⟨p2,p3,p5,p341350605373,True.intro⟩ (by decide +kernel)

theorem p10240518163751 : Nat.Prime 10240518163751 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,5,5,5,7,1170344933])
    ⟨p2,p5,p5,p5,p5,p7,p1170344933,True.intro⟩ (by decide +kernel)

theorem p10240518176597 : Nat.Prime 10240518176597 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,257,9961593557])
    ⟨p2,p2,p257,p9961593557,True.intro⟩ (by decide +kernel)

theorem p10240518176621 : Nat.Prime 10240518176621 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,31,47,351424783])
    ⟨p2,p2,p5,p31,p47,p351424783,True.intro⟩ (by decide +kernel)

theorem p10240518179173 : Nat.Prime 10240518179173 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853376514931])
    ⟨p2,p2,p3,p853376514931,True.intro⟩ (by decide +kernel)

theorem p10240518202247 : Nat.Prime 10240518202247 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120259101123])
    ⟨p2,p5120259101123,True.intro⟩ (by decide +kernel)

theorem p10240518203611 : Nat.Prime 10240518203611 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,109,3131656943])
    ⟨p2,p3,p5,p109,p3131656943,True.intro⟩ (by decide +kernel)

theorem p10240518207559 : Nat.Prime 10240518207559 :=
  prime_packet (g:=21) (width:=45) (qs:=[2,3,17,29,31,111676571])
    ⟨p2,p3,p17,p29,p31,p111676571,True.intro⟩ (by decide +kernel)

theorem p10240518210121 : Nat.Prime 10240518210121 :=
  prime_packet (g:=21) (width:=45) (qs:=[2,2,2,3,3,5,11,2585989447])
    ⟨p2,p2,p2,p3,p3,p5,p11,p2585989447,True.intro⟩ (by decide +kernel)

theorem p10240518210337 : Nat.Prime 10240518210337 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,3,967,36770791])
    ⟨p2,p2,p2,p2,p2,p3,p3,p967,p36770791,True.intro⟩ (by decide +kernel)

theorem p10240518215471 : Nat.Prime 10240518215471 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,199,683,7534391])
    ⟨p2,p5,p199,p683,p7534391,True.intro⟩ (by decide +kernel)

theorem p10240518216947 : Nat.Prime 10240518216947 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,47,108941683159])
    ⟨p2,p47,p108941683159,True.intro⟩ (by decide +kernel)

theorem p10240518218071 : Nat.Prime 10240518218071 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,7,719,67822493])
    ⟨p2,p3,p5,p7,p719,p67822493,True.intro⟩ (by decide +kernel)

theorem p10240518220657 : Nat.Prime 10240518220657 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,213344129597])
    ⟨p2,p2,p2,p2,p3,p213344129597,True.intro⟩ (by decide +kernel)

theorem p10240518222581 : Nat.Prime 10240518222581 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,29,17656065901])
    ⟨p2,p2,p5,p29,p17656065901,True.intro⟩ (by decide +kernel)

theorem p10240518222959 : Nat.Prime 10240518222959 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,83,97,10993,57853])
    ⟨p2,p83,p97,p10993,p57853,True.intro⟩ (by decide +kernel)

theorem p10240518227867 : Nat.Prime 10240518227867 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3727,6199,221621])
    ⟨p2,p3727,p6199,p221621,True.intro⟩ (by decide +kernel)

theorem p10240518227893 : Nat.Prime 10240518227893 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,37,881,26179603])
    ⟨p2,p2,p3,p37,p881,p26179603,True.intro⟩ (by decide +kernel)

theorem p10240518229867 : Nat.Prime 10240518229867 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,3,73,865932541])
    ⟨p2,p3,p3,p3,p3,p73,p865932541,True.intro⟩ (by decide +kernel)

theorem p10240518230849 : Nat.Prime 10240518230849 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,17,619,1223,12433])
    ⟨p2,p2,p2,p2,p2,p2,p17,p619,p1223,p12433,True.intro⟩ (by decide +kernel)

theorem p10240518230857 : Nat.Prime 10240518230857 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,84631,1680583])
    ⟨p2,p2,p2,p3,p3,p84631,p1680583,True.intro⟩ (by decide +kernel)

theorem p10240518231043 : Nat.Prime 10240518231043 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,53,599,4887371])
    ⟨p2,p3,p11,p53,p599,p4887371,True.intro⟩ (by decide +kernel)

theorem p10240518231247 : Nat.Prime 10240518231247 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,225931,7554311])
    ⟨p2,p3,p225931,p7554311,True.intro⟩ (by decide +kernel)

theorem p10240518231319 : Nat.Prime 10240518231319 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,191,4423,2020321])
    ⟨p2,p3,p191,p4423,p2020321,True.intro⟩ (by decide +kernel)

theorem p10240518233459 : Nat.Prime 10240518233459 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,9631,531643559])
    ⟨p2,p9631,p531643559,True.intro⟩ (by decide +kernel)

theorem p10240518233903 : Nat.Prime 10240518233903 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,271,1717631371])
    ⟨p2,p11,p271,p1717631371,True.intro⟩ (by decide +kernel)

theorem p10240518234619 : Nat.Prime 10240518234619 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,7,47,576411023])
    ⟨p2,p3,p3,p3,p7,p47,p576411023,True.intro⟩ (by decide +kernel)

theorem p10240518237619 : Nat.Prime 10240518237619 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,109,15658284767])
    ⟨p2,p3,p109,p15658284767,True.intro⟩ (by decide +kernel)

theorem p10240518238567 : Nat.Prime 10240518238567 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,7,11,17,41,47,96661])
    ⟨p2,p3,p7,p7,p11,p17,p41,p47,p96661,True.intro⟩ (by decide +kernel)

theorem p10240518248581 : Nat.Prime 10240518248581 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,701,243474043])
    ⟨p2,p2,p3,p5,p701,p243474043,True.intro⟩ (by decide +kernel)

theorem p10240518248591 : Nat.Prime 10240518248591 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,7,2039,71747483])
    ⟨p2,p5,p7,p2039,p71747483,True.intro⟩ (by decide +kernel)

theorem p10240518248759 : Nat.Prime 10240518248759 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,7,419,1103,226103])
    ⟨p2,p7,p7,p419,p1103,p226103,True.intro⟩ (by decide +kernel)

theorem p10240518253783 : Nat.Prime 10240518253783 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,1706753042297])
    ⟨p2,p3,p1706753042297,True.intro⟩ (by decide +kernel)

theorem p10240518259511 : Nat.Prime 10240518259511 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,7,11,11,17,2549,27901])
    ⟨p2,p5,p7,p11,p11,p17,p2549,p27901,True.intro⟩ (by decide +kernel)

theorem p10240518263237 : Nat.Prime 10240518263237 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,36947,69291947])
    ⟨p2,p2,p36947,p69291947,True.intro⟩ (by decide +kernel)

theorem p10240518263281 : Nat.Prime 10240518263281 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,5,233,683,268123])
    ⟨p2,p2,p2,p2,p3,p5,p233,p683,p268123,True.intro⟩ (by decide +kernel)

theorem p10240518263999 : Nat.Prime 10240518263999 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,11,17,27381064877])
    ⟨p2,p11,p17,p27381064877,True.intro⟩ (by decide +kernel)

theorem p10240518264313 : Nat.Prime 10240518264313 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,2,2,3,7,2099,29040241])
    ⟨p2,p2,p2,p3,p7,p2099,p29040241,True.intro⟩ (by decide +kernel)

theorem p10240518264433 : Nat.Prime 10240518264433 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,53,109,277,133321])
    ⟨p2,p2,p2,p2,p3,p53,p109,p277,p133321,True.intro⟩ (by decide +kernel)

theorem p10240518264517 : Nat.Prime 10240518264517 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,284458840681])
    ⟨p2,p2,p3,p3,p284458840681,True.intro⟩ (by decide +kernel)

theorem p10240518264653 : Nat.Prime 10240518264653 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,19,6469,1602241])
    ⟨p2,p2,p13,p19,p6469,p1602241,True.intro⟩ (by decide +kernel)

theorem p10240518264731 : Nat.Prime 10240518264731 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,13,67,229,5134147])
    ⟨p2,p5,p13,p67,p229,p5134147,True.intro⟩ (by decide +kernel)

theorem p10240518264881 : Nat.Prime 10240518264881 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,5,19,23,373,785311])
    ⟨p2,p2,p2,p2,p5,p19,p23,p373,p785311,True.intro⟩ (by decide +kernel)

theorem p10240518264983 : Nat.Prime 10240518264983 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120259132491])
    ⟨p2,p5120259132491,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
