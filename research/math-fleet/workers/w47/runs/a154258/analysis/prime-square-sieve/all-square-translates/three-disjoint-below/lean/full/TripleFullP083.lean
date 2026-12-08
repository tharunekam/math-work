import AllSquareTriples
import TripleFullP000
import TripleFullP015
import TripleFullP006
import TripleFullP001
import TripleFullP018
import TripleFullP038
import TripleFullP053
import TripleFullP002
import TripleFullP010
import TripleFullP013
import TripleFullP030
import TripleFullP009
import TripleFullP040
import TripleFullP047
import TripleFullP059
import TripleFullP044
import TripleFullP022
import TripleFullP037
import TripleFullP004
import TripleFullP071
import TripleFullP043
import TripleFullP003
import TripleFullP014
import TripleFullP020
import TripleFullP007
import TripleFullP034
import TripleFullP049
import TripleFullP078
import TripleFullP005
import TripleFullP029
import TripleFullP008
import TripleFullP061
import TripleFullP067
import TripleFullP039
import TripleFullP028
import TripleFullP032
import TripleFullP031
import TripleFullP012
import TripleFullP072
import TripleFullP058

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p4721137 : Nat.Prime 4721137 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,2,2,3,7,14051])
    ⟨p2,p2,p2,p2,p3,p7,p14051,True.intro⟩ (by decide +kernel)

theorem p4723097 : Nat.Prime 4723097 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,7,19,23,193])
    ⟨p2,p2,p2,p7,p19,p23,p193,True.intro⟩ (by decide +kernel)

theorem p4731043 : Nat.Prime 4731043 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3,37,101,211])
    ⟨p2,p3,p37,p101,p211,True.intro⟩ (by decide +kernel)

theorem p4733441 : Nat.Prime 4733441 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,2,2,2,2,2,5,43,43])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,p43,p43,True.intro⟩ (by decide +kernel)

theorem p4744609 : Nat.Prime 4744609 :=
  prime_packet (g:=34) (width:=24) (qs:=[2,2,2,2,2,3,11,4493])
    ⟨p2,p2,p2,p2,p2,p3,p11,p4493,True.intro⟩ (by decide +kernel)

theorem p4745339 : Nat.Prime 4745339 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,13,229,797])
    ⟨p2,p13,p229,p797,True.intro⟩ (by decide +kernel)

theorem p4747703 : Nat.Prime 4747703 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,131,18121])
    ⟨p2,p131,p18121,True.intro⟩ (by decide +kernel)

theorem p4754551 : Nat.Prime 4754551 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,3,5,5,29,1093])
    ⟨p2,p3,p5,p5,p29,p1093,True.intro⟩ (by decide +kernel)

theorem p4758959 : Nat.Prime 4758959 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,29,82051])
    ⟨p2,p29,p82051,True.intro⟩ (by decide +kernel)

theorem p4759577 : Nat.Prime 4759577 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,19,173,181])
    ⟨p2,p2,p2,p19,p173,p181,True.intro⟩ (by decide +kernel)

theorem p4763359 : Nat.Prime 4763359 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,3,264631])
    ⟨p2,p3,p3,p264631,True.intro⟩ (by decide +kernel)

theorem p4767757 : Nat.Prime 4767757 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,7,211,269])
    ⟨p2,p2,p3,p7,p211,p269,True.intro⟩ (by decide +kernel)

theorem p4778041 : Nat.Prime 4778041 :=
  prime_packet (g:=26) (width:=24) (qs:=[2,2,2,3,5,29,1373])
    ⟨p2,p2,p2,p3,p5,p29,p1373,True.intro⟩ (by decide +kernel)

theorem p4785289 : Nat.Prime 4785289 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,2,2,3,23,8669])
    ⟨p2,p2,p2,p3,p23,p8669,True.intro⟩ (by decide +kernel)

theorem p4794931 : Nat.Prime 4794931 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,3,3,5,7,43,59])
    ⟨p2,p3,p3,p3,p5,p7,p43,p59,True.intro⟩ (by decide +kernel)

theorem p4802299 : Nat.Prime 4802299 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,71,11273])
    ⟨p2,p3,p71,p11273,True.intro⟩ (by decide +kernel)

theorem p4837213 : Nat.Prime 4837213 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,3,3,3,44789])
    ⟨p2,p2,p3,p3,p3,p44789,True.intro⟩ (by decide +kernel)

theorem p4845793 : Nat.Prime 4845793 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,2,2,2,3,7,7211])
    ⟨p2,p2,p2,p2,p2,p3,p7,p7211,True.intro⟩ (by decide +kernel)

theorem p4866557 : Nat.Prime 4866557 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,17,59,1213])
    ⟨p2,p2,p17,p59,p1213,True.intro⟩ (by decide +kernel)

theorem p4873801 : Nat.Prime 4873801 :=
  prime_packet (g:=17) (width:=24) (qs:=[2,2,2,3,5,5,8123])
    ⟨p2,p2,p2,p3,p5,p5,p8123,True.intro⟩ (by decide +kernel)

theorem p4875677 : Nat.Prime 4875677 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,13,93763])
    ⟨p2,p2,p13,p93763,True.intro⟩ (by decide +kernel)

theorem p4883311 : Nat.Prime 4883311 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,3,5,29,1871])
    ⟨p2,p3,p3,p5,p29,p1871,True.intro⟩ (by decide +kernel)

theorem p4887371 : Nat.Prime 4887371 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,5,19,29,887])
    ⟨p2,p5,p19,p29,p887,True.intro⟩ (by decide +kernel)

theorem p4888841 : Nat.Prime 4888841 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,5,11,41,271])
    ⟨p2,p2,p2,p5,p11,p41,p271,True.intro⟩ (by decide +kernel)

theorem p4894583 : Nat.Prime 4894583 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,7,11,37,859])
    ⟨p2,p7,p11,p37,p859,True.intro⟩ (by decide +kernel)

theorem p4897567 : Nat.Prime 4897567 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3,3,31,67,131])
    ⟨p2,p3,p3,p31,p67,p131,True.intro⟩ (by decide +kernel)

theorem p4908811 : Nat.Prime 4908811 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,5,163627])
    ⟨p2,p3,p5,p163627,True.intro⟩ (by decide +kernel)

theorem p4924597 : Nat.Prime 4924597 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,410383])
    ⟨p2,p2,p3,p410383,True.intro⟩ (by decide +kernel)

theorem p4924841 : Nat.Prime 4924841 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,2,5,123121])
    ⟨p2,p2,p2,p5,p123121,True.intro⟩ (by decide +kernel)

theorem p4941901 : Nat.Prime 4941901 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,3,3,5,5,17,17,19])
    ⟨p2,p2,p3,p3,p5,p5,p17,p17,p19,True.intro⟩ (by decide +kernel)

theorem p4944101 : Nat.Prime 4944101 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,5,5,7,7,1009])
    ⟨p2,p2,p5,p5,p7,p7,p1009,True.intro⟩ (by decide +kernel)

theorem p4948231 : Nat.Prime 4948231 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,5,7,23563])
    ⟨p2,p3,p5,p7,p23563,True.intro⟩ (by decide +kernel)

theorem p4956521 : Nat.Prime 4956521 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,5,17,37,197])
    ⟨p2,p2,p2,p5,p17,p37,p197,True.intro⟩ (by decide +kernel)

theorem p4962751 : Nat.Prime 4962751 :=
  prime_packet (g:=15) (width:=24) (qs:=[2,3,5,5,5,13,509])
    ⟨p2,p3,p5,p5,p5,p13,p509,True.intro⟩ (by decide +kernel)

theorem p4964417 : Nat.Prime 4964417 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,2,2,77569])
    ⟨p2,p2,p2,p2,p2,p2,p77569,True.intro⟩ (by decide +kernel)

theorem p4965347 : Nat.Prime 4965347 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,19,41,3187])
    ⟨p2,p19,p41,p3187,True.intro⟩ (by decide +kernel)

theorem p4965869 : Nat.Prime 4965869 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,1241467])
    ⟨p2,p2,p1241467,True.intro⟩ (by decide +kernel)

theorem p4974773 : Nat.Prime 4974773 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,11,113063])
    ⟨p2,p2,p11,p113063,True.intro⟩ (by decide +kernel)

theorem p4974883 : Nat.Prime 4974883 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3,11,75377])
    ⟨p2,p3,p11,p75377,True.intro⟩ (by decide +kernel)

theorem p4981519 : Nat.Prime 4981519 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,3,109,2539])
    ⟨p2,p3,p3,p109,p2539,True.intro⟩ (by decide +kernel)

theorem p4982629 : Nat.Prime 4982629 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,7,23,2579])
    ⟨p2,p2,p3,p7,p23,p2579,True.intro⟩ (by decide +kernel)

theorem p4983647 : Nat.Prime 4983647 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,193,12911])
    ⟨p2,p193,p12911,True.intro⟩ (by decide +kernel)

theorem p4996457 : Nat.Prime 4996457 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,31,20147])
    ⟨p2,p2,p2,p31,p20147,True.intro⟩ (by decide +kernel)

theorem p4997539 : Nat.Prime 4997539 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,3,3,3,3,7,13,113])
    ⟨p2,p3,p3,p3,p3,p3,p7,p13,p113,True.intro⟩ (by decide +kernel)

theorem p5006233 : Nat.Prime 5006233 :=
  prime_packet (g:=10) (width:=24) (qs:=[2,2,2,3,3,3,7,7,11,43])
    ⟨p2,p2,p2,p3,p3,p3,p7,p7,p11,p43,True.intro⟩ (by decide +kernel)

theorem p5019389 : Nat.Prime 5019389 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,11,114077])
    ⟨p2,p2,p11,p114077,True.intro⟩ (by decide +kernel)

theorem p5021519 : Nat.Prime 5021519 :=
  prime_packet (g:=19) (width:=24) (qs:=[2,101,24859])
    ⟨p2,p101,p24859,True.intro⟩ (by decide +kernel)

theorem p5023651 : Nat.Prime 5023651 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,5,5,107,313])
    ⟨p2,p3,p5,p5,p107,p313,True.intro⟩ (by decide +kernel)

theorem p5024269 : Nat.Prime 5024269 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,3,3,3,3,3,1723])
    ⟨p2,p2,p3,p3,p3,p3,p3,p3,p1723,True.intro⟩ (by decide +kernel)

theorem p5042299 : Nat.Prime 5042299 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,181,4643])
    ⟨p2,p3,p181,p4643,True.intro⟩ (by decide +kernel)

theorem p5059573 : Nat.Prime 5059573 :=
  prime_packet (g:=15) (width:=24) (qs:=[2,2,3,7,29,31,67])
    ⟨p2,p2,p3,p7,p29,p31,p67,True.intro⟩ (by decide +kernel)

theorem p5060449 : Nat.Prime 5060449 :=
  prime_packet (g:=19) (width:=24) (qs:=[2,2,2,2,2,3,3,3,5857])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p5857,True.intro⟩ (by decide +kernel)

theorem p5064277 : Nat.Prime 5064277 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,3,7,60289])
    ⟨p2,p2,p3,p7,p60289,True.intro⟩ (by decide +kernel)

theorem p5065139 : Nat.Prime 5065139 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,13,194813])
    ⟨p2,p13,p194813,True.intro⟩ (by decide +kernel)

theorem p5069513 : Nat.Prime 5069513 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,2,7,90527])
    ⟨p2,p2,p2,p7,p90527,True.intro⟩ (by decide +kernel)

theorem p5071343 : Nat.Prime 5071343 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2535671])
    ⟨p2,p2535671,True.intro⟩ (by decide +kernel)

theorem p5073923 : Nat.Prime 5073923 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,7,17,21319])
    ⟨p2,p7,p17,p21319,True.intro⟩ (by decide +kernel)

theorem p5081941 : Nat.Prime 5081941 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,3,3,3,5,3137])
    ⟨p2,p2,p3,p3,p3,p3,p5,p3137,True.intro⟩ (by decide +kernel)

theorem p5089061 : Nat.Prime 5089061 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,5,53,4801])
    ⟨p2,p2,p5,p53,p4801,True.intro⟩ (by decide +kernel)

theorem p5092183 : Nat.Prime 5092183 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,3,79,3581])
    ⟨p2,p3,p3,p79,p3581,True.intro⟩ (by decide +kernel)

theorem p5106823 : Nat.Prime 5106823 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,7,121591])
    ⟨p2,p3,p7,p121591,True.intro⟩ (by decide +kernel)

theorem p5134147 : Nat.Prime 5134147 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,577,1483])
    ⟨p2,p3,p577,p1483,True.intro⟩ (by decide +kernel)

theorem p5140687 : Nat.Prime 5140687 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,373,2297])
    ⟨p2,p3,p373,p2297,True.intro⟩ (by decide +kernel)

theorem p5153647 : Nat.Prime 5153647 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,61,14081])
    ⟨p2,p3,p61,p14081,True.intro⟩ (by decide +kernel)

theorem p5156803 : Nat.Prime 5156803 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,3,7,40927])
    ⟨p2,p3,p3,p7,p40927,True.intro⟩ (by decide +kernel)

theorem p5165453 : Nat.Prime 5165453 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,193,6691])
    ⟨p2,p2,p193,p6691,True.intro⟩ (by decide +kernel)

theorem p5171843 : Nat.Prime 5171843 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,13,17,11701])
    ⟨p2,p13,p17,p11701,True.intro⟩ (by decide +kernel)

theorem p5182091 : Nat.Prime 5182091 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,5,518209])
    ⟨p2,p5,p518209,True.intro⟩ (by decide +kernel)

theorem p5206661 : Nat.Prime 5206661 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,5,29,47,191])
    ⟨p2,p2,p5,p29,p47,p191,True.intro⟩ (by decide +kernel)

theorem p5208727 : Nat.Prime 5208727 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,868121])
    ⟨p2,p3,p868121,True.intro⟩ (by decide +kernel)

theorem p5216129 : Nat.Prime 5216129 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,2,2,2,40751])
    ⟨p2,p2,p2,p2,p2,p2,p2,p40751,True.intro⟩ (by decide +kernel)

theorem p5230741 : Nat.Prime 5230741 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,3,5,87179])
    ⟨p2,p2,p3,p5,p87179,True.intro⟩ (by decide +kernel)

theorem p5232671 : Nat.Prime 5232671 :=
  prime_packet (g:=13) (width:=24) (qs:=[2,5,43,43,283])
    ⟨p2,p5,p43,p43,p283,True.intro⟩ (by decide +kernel)

theorem p5234659 : Nat.Prime 5234659 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,11,13,6101])
    ⟨p2,p3,p11,p13,p6101,True.intro⟩ (by decide +kernel)

theorem p5240357 : Nat.Prime 5240357 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,11,119099])
    ⟨p2,p2,p11,p119099,True.intro⟩ (by decide +kernel)

theorem p5241239 : Nat.Prime 5241239 :=
  prime_packet (g:=11) (width:=24) (qs:=[2,2620619])
    ⟨p2,p2620619,True.intro⟩ (by decide +kernel)

theorem p5258027 : Nat.Prime 5258027 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,67,39239])
    ⟨p2,p67,p39239,True.intro⟩ (by decide +kernel)

theorem p5260627 : Nat.Prime 5260627 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,3,3,3,7,4639])
    ⟨p2,p3,p3,p3,p3,p7,p4639,True.intro⟩ (by decide +kernel)

theorem p5262757 : Nat.Prime 5262757 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,3,181,2423])
    ⟨p2,p2,p3,p181,p2423,True.intro⟩ (by decide +kernel)

theorem p5278573 : Nat.Prime 5278573 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,3,13,11279])
    ⟨p2,p2,p3,p3,p13,p11279,True.intro⟩ (by decide +kernel)

theorem p5283701 : Nat.Prime 5283701 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,5,5,52837])
    ⟨p2,p2,p5,p5,p52837,True.intro⟩ (by decide +kernel)

theorem p5283983 : Nat.Prime 5283983 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,11,461,521])
    ⟨p2,p11,p461,p521,True.intro⟩ (by decide +kernel)

theorem p5290099 : Nat.Prime 5290099 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,11,80153])
    ⟨p2,p3,p11,p80153,True.intro⟩ (by decide +kernel)

theorem p5314159 : Nat.Prime 5314159 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,3,3,83,3557])
    ⟨p2,p3,p3,p83,p3557,True.intro⟩ (by decide +kernel)

theorem p5316083 : Nat.Prime 5316083 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,23,163,709])
    ⟨p2,p23,p163,p709,True.intro⟩ (by decide +kernel)

theorem p5328581 : Nat.Prime 5328581 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,5,157,1697])
    ⟨p2,p2,p5,p157,p1697,True.intro⟩ (by decide +kernel)

theorem p5330309 : Nat.Prime 5330309 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,367,3631])
    ⟨p2,p2,p367,p3631,True.intro⟩ (by decide +kernel)

theorem p5334671 : Nat.Prime 5334671 :=
  prime_packet (g:=11) (width:=24) (qs:=[2,5,11,48497])
    ⟨p2,p5,p11,p48497,True.intro⟩ (by decide +kernel)

theorem p5341871 : Nat.Prime 5341871 :=
  prime_packet (g:=13) (width:=24) (qs:=[2,5,53,10079])
    ⟨p2,p5,p53,p10079,True.intro⟩ (by decide +kernel)

theorem p5373727 : Nat.Prime 5373727 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,31,167,173])
    ⟨p2,p3,p31,p167,p173,True.intro⟩ (by decide +kernel)

theorem p5380237 : Nat.Prime 5380237 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,3,3,3,31,1607])
    ⟨p2,p2,p3,p3,p3,p31,p1607,True.intro⟩ (by decide +kernel)

theorem p5382103 : Nat.Prime 5382103 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3,11,81547])
    ⟨p2,p3,p11,p81547,True.intro⟩ (by decide +kernel)

theorem p5383303 : Nat.Prime 5383303 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3,181,4957])
    ⟨p2,p3,p181,p4957,True.intro⟩ (by decide +kernel)

theorem p5388893 : Nat.Prime 5388893 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,1347223])
    ⟨p2,p2,p1347223,True.intro⟩ (by decide +kernel)

theorem p5397247 : Nat.Prime 5397247 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3,3,3,127,787])
    ⟨p2,p3,p3,p3,p127,p787,True.intro⟩ (by decide +kernel)

theorem p5398499 : Nat.Prime 5398499 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,7,385607])
    ⟨p2,p7,p385607,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
