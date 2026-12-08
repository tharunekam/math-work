import FourSetWitness
import FourProofP000
import FourProofP001
import FourProofP011
import FourProofP010
import FourProofP008
import FourProofP019
import FourProofP006
import FourProofP016
import FourProofP009
import FourProofP002
import FourProofP004
import FourProofP014
import FourProofP012
import FourProofP017
import FourProofP015
import FourProofP007
import FourProofP005
import FourProofP003
import FourProofP018
import FourProofP013

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem p72100909 : Nat.Prime 72100909 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,2,3,3,3,11,137,443])
    ⟨p2,p2,p3,p3,p3,p11,p137,p443,True.intro⟩ (by decide +kernel)

theorem p76286279 : Nat.Prime 76286279 :=
  prime_packet (g:=17) (width:=28) (qs:=[2,131,291169])
    ⟨p2,p131,p291169,True.intro⟩ (by decide +kernel)

theorem p76659929 : Nat.Prime 76659929 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,73,131267])
    ⟨p2,p2,p2,p73,p131267,True.intro⟩ (by decide +kernel)

theorem p84614041 : Nat.Prime 84614041 :=
  prime_packet (g:=11) (width:=28) (qs:=[2,2,2,3,3,5,7,33577])
    ⟨p2,p2,p2,p3,p3,p5,p7,p33577,True.intro⟩ (by decide +kernel)

theorem p85472027 : Nat.Prime 85472027 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,251,170263])
    ⟨p2,p251,p170263,True.intro⟩ (by decide +kernel)

theorem p87448331 : Nat.Prime 87448331 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,5,8744833])
    ⟨p2,p5,p8744833,True.intro⟩ (by decide +kernel)

theorem p93400051 : Nat.Prime 93400051 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,3,5,5,41,15187])
    ⟨p2,p3,p5,p5,p41,p15187,True.intro⟩ (by decide +kernel)

theorem p95136001 : Nat.Prime 95136001 :=
  prime_packet (g:=17) (width:=28) (qs:=[2,2,2,2,2,2,2,2,3,5,5,5,991])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p5,p5,p991,True.intro⟩ (by decide +kernel)

theorem p96925217 : Nat.Prime 96925217 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,2,3028913])
    ⟨p2,p2,p2,p2,p2,p3028913,True.intro⟩ (by decide +kernel)

theorem p99500341 : Nat.Prime 99500341 :=
  prime_packet (g:=6) (width:=28) (qs:=[2,2,3,5,19,87281])
    ⟨p2,p2,p3,p5,p19,p87281,True.intro⟩ (by decide +kernel)

theorem p106511617 : Nat.Prime 106511617 :=
  prime_packet (g:=15) (width:=28) (qs:=[2,2,2,2,2,2,2,2,3,3,46229])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p46229,True.intro⟩ (by decide +kernel)

theorem p111322073 : Nat.Prime 111322073 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,61,149,1531])
    ⟨p2,p2,p2,p61,p149,p1531,True.intro⟩ (by decide +kernel)

theorem p120270407 : Nat.Prime 120270407 :=
  prime_packet (g:=5) (width:=28) (qs:=[2,61,233,4231])
    ⟨p2,p61,p233,p4231,True.intro⟩ (by decide +kernel)

theorem p127051649 : Nat.Prime 127051649 :=
  prime_packet (g:=3) (width:=28) (qs:=[2,2,2,2,2,2,2,992591])
    ⟨p2,p2,p2,p2,p2,p2,p2,p992591,True.intro⟩ (by decide +kernel)

theorem p132336803 : Nat.Prime 132336803 :=
  prime_packet (g:=2) (width:=28) (qs:=[2,13,13,23,29,587])
    ⟨p2,p13,p13,p23,p29,p587,True.intro⟩ (by decide +kernel)

theorem p144342119 : Nat.Prime 144342119 :=
  prime_packet (g:=11) (width:=29) (qs:=[2,4493,16063])
    ⟨p2,p4493,p16063,True.intro⟩ (by decide +kernel)

theorem p146026817 : Nat.Prime 146026817 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,2,2,13,13,23,587])
    ⟨p2,p2,p2,p2,p2,p2,p13,p13,p23,p587,True.intro⟩ (by decide +kernel)

theorem p152701147 : Nat.Prime 152701147 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,3,3,13,37,5879])
    ⟨p2,p3,p3,p3,p13,p37,p5879,True.intro⟩ (by decide +kernel)

theorem p189406331 : Nat.Prime 189406331 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,5,37,511909])
    ⟨p2,p5,p37,p511909,True.intro⟩ (by decide +kernel)

theorem p202375451 : Nat.Prime 202375451 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,5,5,4047509])
    ⟨p2,p5,p5,p4047509,True.intro⟩ (by decide +kernel)

theorem p206354761 : Nat.Prime 206354761 :=
  prime_packet (g:=17) (width:=29) (qs:=[2,2,2,3,5,1719623])
    ⟨p2,p2,p2,p3,p5,p1719623,True.intro⟩ (by decide +kernel)

theorem p206900957 : Nat.Prime 206900957 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,19,47,57923])
    ⟨p2,p2,p19,p47,p57923,True.intro⟩ (by decide +kernel)

theorem p222156041 : Nat.Prime 222156041 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,5,41,135461])
    ⟨p2,p2,p2,p5,p41,p135461,True.intro⟩ (by decide +kernel)

theorem p227925793 : Nat.Prime 227925793 :=
  prime_packet (g:=10) (width:=29) (qs:=[2,2,2,2,2,3,3,3,263803])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p263803,True.intro⟩ (by decide +kernel)

theorem p242129399 : Nat.Prime 242129399 :=
  prime_packet (g:=7) (width:=29) (qs:=[2,7,647,26731])
    ⟨p2,p7,p647,p26731,True.intro⟩ (by decide +kernel)

theorem p249315491 : Nat.Prime 249315491 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,5,173,211,683])
    ⟨p2,p5,p173,p211,p683,True.intro⟩ (by decide +kernel)

theorem p250189579 : Nat.Prime 250189579 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,3,17,97,8429])
    ⟨p2,p3,p3,p17,p97,p8429,True.intro⟩ (by decide +kernel)

theorem p264048133 : Nat.Prime 264048133 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,29,37,20507])
    ⟨p2,p2,p3,p29,p37,p20507,True.intro⟩ (by decide +kernel)

theorem p292455973 : Nat.Prime 292455973 :=
  prime_packet (g:=2) (width:=30) (qs:=[2,2,3,3,199,40823])
    ⟨p2,p2,p3,p3,p199,p40823,True.intro⟩ (by decide +kernel)

theorem p299331859 : Nat.Prime 299331859 :=
  prime_packet (g:=2) (width:=30) (qs:=[2,3,7,43,107,1549])
    ⟨p2,p3,p7,p43,p107,p1549,True.intro⟩ (by decide +kernel)

theorem p300429293 : Nat.Prime 300429293 :=
  prime_packet (g:=2) (width:=30) (qs:=[2,2,19,3953017])
    ⟨p2,p2,p19,p3953017,True.intro⟩ (by decide +kernel)

theorem p302397059 : Nat.Prime 302397059 :=
  prime_packet (g:=2) (width:=30) (qs:=[2,41,3687769])
    ⟨p2,p41,p3687769,True.intro⟩ (by decide +kernel)

theorem p331820539 : Nat.Prime 331820539 :=
  prime_packet (g:=7) (width:=30) (qs:=[2,3,7,2137,3697])
    ⟨p2,p3,p7,p2137,p3697,True.intro⟩ (by decide +kernel)

theorem p382839323 : Nat.Prime 382839323 :=
  prime_packet (g:=2) (width:=30) (qs:=[2,19,10074719])
    ⟨p2,p19,p10074719,True.intro⟩ (by decide +kernel)

theorem p398759849 : Nat.Prime 398759849 :=
  prime_packet (g:=3) (width:=30) (qs:=[2,2,2,983,50707])
    ⟨p2,p2,p2,p983,p50707,True.intro⟩ (by decide +kernel)

theorem p406316749 : Nat.Prime 406316749 :=
  prime_packet (g:=13) (width:=30) (qs:=[2,2,3,19,571,3121])
    ⟨p2,p2,p3,p19,p571,p3121,True.intro⟩ (by decide +kernel)

theorem p407325953 : Nat.Prime 407325953 :=
  prime_packet (g:=3) (width:=30) (qs:=[2,2,2,2,2,2,2,2,11,19,23,331])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p11,p19,p23,p331,True.intro⟩ (by decide +kernel)

theorem p462308461 : Nat.Prime 462308461 :=
  prime_packet (g:=2) (width:=30) (qs:=[2,2,3,5,631,12211])
    ⟨p2,p2,p3,p5,p631,p12211,True.intro⟩ (by decide +kernel)

theorem p483957349 : Nat.Prime 483957349 :=
  prime_packet (g:=10) (width:=30) (qs:=[2,2,3,7,67,85991])
    ⟨p2,p2,p3,p7,p67,p85991,True.intro⟩ (by decide +kernel)

theorem p488242187 : Nat.Prime 488242187 :=
  prime_packet (g:=2) (width:=30) (qs:=[2,41,347,17159])
    ⟨p2,p41,p347,p17159,True.intro⟩ (by decide +kernel)

theorem p490197247 : Nat.Prime 490197247 :=
  prime_packet (g:=6) (width:=30) (qs:=[2,3,7,11,1061033])
    ⟨p2,p3,p7,p11,p1061033,True.intro⟩ (by decide +kernel)

theorem p501836639 : Nat.Prime 501836639 :=
  prime_packet (g:=13) (width:=30) (qs:=[2,41,6119959])
    ⟨p2,p41,p6119959,True.intro⟩ (by decide +kernel)

theorem p517470743 : Nat.Prime 517470743 :=
  prime_packet (g:=5) (width:=30) (qs:=[2,89,109,149,179])
    ⟨p2,p89,p109,p149,p179,True.intro⟩ (by decide +kernel)

theorem p559145767 : Nat.Prime 559145767 :=
  prime_packet (g:=3) (width:=31) (qs:=[2,3,157,593573])
    ⟨p2,p3,p157,p593573,True.intro⟩ (by decide +kernel)

theorem p628122259 : Nat.Prime 628122259 :=
  prime_packet (g:=3) (width:=31) (qs:=[2,3,3,137,254713])
    ⟨p2,p3,p3,p137,p254713,True.intro⟩ (by decide +kernel)

theorem p636515459 : Nat.Prime 636515459 :=
  prime_packet (g:=2) (width:=31) (qs:=[2,233,1365913])
    ⟨p2,p233,p1365913,True.intro⟩ (by decide +kernel)

theorem p677194993 : Nat.Prime 677194993 :=
  prime_packet (g:=7) (width:=31) (qs:=[2,2,2,2,3,3,3,3,53,9859])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p53,p9859,True.intro⟩ (by decide +kernel)

theorem p746233877 : Nat.Prime 746233877 :=
  prime_packet (g:=2) (width:=31) (qs:=[2,2,3167,58907])
    ⟨p2,p2,p3167,p58907,True.intro⟩ (by decide +kernel)

theorem p853129553 : Nat.Prime 853129553 :=
  prime_packet (g:=3) (width:=31) (qs:=[2,2,2,2,11,53,91459])
    ⟨p2,p2,p2,p2,p11,p53,p91459,True.intro⟩ (by decide +kernel)

theorem p876822839 : Nat.Prime 876822839 :=
  prime_packet (g:=7) (width:=31) (qs:=[2,17,89,289763])
    ⟨p2,p17,p89,p289763,True.intro⟩ (by decide +kernel)

theorem p996636349 : Nat.Prime 996636349 :=
  prime_packet (g:=2) (width:=31) (qs:=[2,2,3,3,27684343])
    ⟨p2,p2,p3,p3,p27684343,True.intro⟩ (by decide +kernel)

theorem p1045787783 : Nat.Prime 1045787783 :=
  prime_packet (g:=5) (width:=31) (qs:=[2,13,23,61,28669])
    ⟨p2,p13,p23,p61,p28669,True.intro⟩ (by decide +kernel)

theorem p1092795257 : Nat.Prime 1092795257 :=
  prime_packet (g:=3) (width:=32) (qs:=[2,2,2,7,7,7,398249])
    ⟨p2,p2,p2,p7,p7,p7,p398249,True.intro⟩ (by decide +kernel)

theorem p1224033469 : Nat.Prime 1224033469 :=
  prime_packet (g:=6) (width:=32) (qs:=[2,2,3,7,71,205237])
    ⟨p2,p2,p3,p7,p71,p205237,True.intro⟩ (by decide +kernel)

theorem p1278169507 : Nat.Prime 1278169507 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,3,3,41,1731937])
    ⟨p2,p3,p3,p41,p1731937,True.intro⟩ (by decide +kernel)

theorem p1296740629 : Nat.Prime 1296740629 :=
  prime_packet (g:=6) (width:=32) (qs:=[2,2,3,3,37,973529])
    ⟨p2,p2,p3,p3,p37,p973529,True.intro⟩ (by decide +kernel)

theorem p1525612183 : Nat.Prime 1525612183 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,3,19,13382563])
    ⟨p2,p3,p19,p13382563,True.intro⟩ (by decide +kernel)

theorem p1602895823 : Nat.Prime 1602895823 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,11,19,761,5039])
    ⟨p2,p11,p19,p761,p5039,True.intro⟩ (by decide +kernel)

theorem p1934792203 : Nat.Prime 1934792203 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,3,7,17,2709793])
    ⟨p2,p3,p7,p17,p2709793,True.intro⟩ (by decide +kernel)

theorem p2056701461 : Nat.Prime 2056701461 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,2,5,11,29,479,673])
    ⟨p2,p2,p5,p11,p29,p479,p673,True.intro⟩ (by decide +kernel)

theorem p2091575567 : Nat.Prime 2091575567 :=
  prime_packet (g:=5) (width:=32) (qs:=[2,1045787783])
    ⟨p2,p1045787783,True.intro⟩ (by decide +kernel)

theorem p2130747067 : Nat.Prime 2130747067 :=
  prime_packet (g:=2) (width:=32) (qs:=[2,3,3,3,7,7,805271])
    ⟨p2,p3,p3,p3,p7,p7,p805271,True.intro⟩ (by decide +kernel)

theorem p2151385597 : Nat.Prime 2151385597 :=
  prime_packet (g:=5) (width:=33) (qs:=[2,2,3,3,3,3,6640079])
    ⟨p2,p2,p3,p3,p3,p3,p6640079,True.intro⟩ (by decide +kernel)

theorem p2202677831 : Nat.Prime 2202677831 :=
  prime_packet (g:=7) (width:=33) (qs:=[2,5,6337,34759])
    ⟨p2,p5,p6337,p34759,True.intro⟩ (by decide +kernel)

theorem p2202695569 : Nat.Prime 2202695569 :=
  prime_packet (g:=11) (width:=33) (qs:=[2,2,2,2,3,3,1489,10273])
    ⟨p2,p2,p2,p2,p3,p3,p1489,p10273,True.intro⟩ (by decide +kernel)

theorem p2202705503 : Nat.Prime 2202705503 :=
  prime_packet (g:=5) (width:=33) (qs:=[2,523,2105837])
    ⟨p2,p523,p2105837,True.intro⟩ (by decide +kernel)

theorem p2288588371 : Nat.Prime 2288588371 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,3,5,76286279])
    ⟨p2,p3,p5,p76286279,True.intro⟩ (by decide +kernel)

theorem p2333196293 : Nat.Prime 2333196293 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,7,197,422987])
    ⟨p2,p2,p7,p197,p422987,True.intro⟩ (by decide +kernel)

theorem p2555666369 : Nat.Prime 2555666369 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,2,2,2,2,2,37,1079251])
    ⟨p2,p2,p2,p2,p2,p2,p37,p1079251,True.intro⟩ (by decide +kernel)

theorem p2670304207 : Nat.Prime 2670304207 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,3,17,26179453])
    ⟨p2,p3,p17,p26179453,True.intro⟩ (by decide +kernel)

theorem p3080387693 : Nat.Prime 3080387693 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,17,19,163,14627])
    ⟨p2,p2,p17,p19,p163,p14627,True.intro⟩ (by decide +kernel)

theorem p3833935213 : Nat.Prime 3833935213 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,3,43,7430107])
    ⟨p2,p2,p3,p43,p7430107,True.intro⟩ (by decide +kernel)

theorem p3867275329 : Nat.Prime 3867275329 :=
  prime_packet (g:=13) (width:=33) (qs:=[2,2,2,2,2,2,3,7,17,193,877])
    ⟨p2,p2,p2,p2,p2,p2,p3,p7,p17,p193,p877,True.intro⟩ (by decide +kernel)

theorem p3867464957 : Nat.Prime 3867464957 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,73,619,21397])
    ⟨p2,p2,p73,p619,p21397,True.intro⟩ (by decide +kernel)

theorem p3867471121 : Nat.Prime 3867471121 :=
  prime_packet (g:=13) (width:=33) (qs:=[2,2,2,2,3,5,1277,12619])
    ⟨p2,p2,p2,p2,p3,p5,p1277,p12619,True.intro⟩ (by decide +kernel)

theorem p3867471631 : Nat.Prime 3867471631 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,3,3,3,5,11,1302179])
    ⟨p2,p3,p3,p3,p5,p11,p1302179,True.intro⟩ (by decide +kernel)

theorem p4063167491 : Nat.Prime 4063167491 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,5,406316749])
    ⟨p2,p5,p406316749,True.intro⟩ (by decide +kernel)

theorem p4063169063 : Nat.Prime 4063169063 :=
  prime_packet (g:=5) (width:=33) (qs:=[2,29,70054639])
    ⟨p2,p29,p70054639,True.intro⟩ (by decide +kernel)

theorem p4063169449 : Nat.Prime 4063169449 :=
  prime_packet (g:=7) (width:=33) (qs:=[2,2,2,3,3,13,4340993])
    ⟨p2,p2,p2,p3,p3,p13,p4340993,True.intro⟩ (by decide +kernel)

theorem p4063169959 : Nat.Prime 4063169959 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,3,677194993])
    ⟨p2,p3,p677194993,True.intro⟩ (by decide +kernel)

end A154258.FourSetSeparation.Inventory
