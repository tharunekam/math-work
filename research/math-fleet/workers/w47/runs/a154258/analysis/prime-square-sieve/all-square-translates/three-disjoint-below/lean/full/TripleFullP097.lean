import AllSquareTriples
import TripleFullP000
import TripleFullP069
import TripleFullP001
import TripleFullP003
import TripleFullP075
import TripleFullP028
import TripleFullP019
import TripleFullP034
import TripleFullP005
import TripleFullP049
import TripleFullP008
import TripleFullP060
import TripleFullP042
import TripleFullP006
import TripleFullP056
import TripleFullP084
import TripleFullP018
import TripleFullP004
import TripleFullP022
import TripleFullP010
import TripleFullP012
import TripleFullP002
import TripleFullP043
import TripleFullP053
import TripleFullP072
import TripleFullP092
import TripleFullP070
import TripleFullP017
import TripleFullP014
import TripleFullP007
import TripleFullP044
import TripleFullP031
import TripleFullP045
import TripleFullP037
import TripleFullP016
import TripleFullP046
import TripleFullP023
import TripleFullP039
import TripleFullP035
import TripleFullP015
import TripleFullP068
import TripleFullP051
import TripleFullP067
import TripleFullP077
import TripleFullP050
import TripleFullP057
import TripleFullP032
import TripleFullP027
import TripleFullP088

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p33370763 : Nat.Prime 33370763 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,17,981493])
    ⟨p2,p17,p981493,True.intro⟩ (by decide +kernel)

theorem p33464729 : Nat.Prime 33464729 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,11,11,181,191])
    ⟨p2,p2,p2,p11,p11,p181,p191,True.intro⟩ (by decide +kernel)

theorem p33476239 : Nat.Prime 33476239 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,3,881,2111])
    ⟨p2,p3,p3,p881,p2111,True.intro⟩ (by decide +kernel)

theorem p33538051 : Nat.Prime 33538051 :=
  prime_packet (g:=15) (width:=26) (qs:=[2,3,3,3,3,5,5,7,7,13,13])
    ⟨p2,p3,p3,p3,p3,p5,p5,p7,p7,p13,p13,True.intro⟩ (by decide +kernel)

theorem p33670159 : Nat.Prime 33670159 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,53,113,937])
    ⟨p2,p3,p53,p113,p937,True.intro⟩ (by decide +kernel)

theorem p33712543 : Nat.Prime 33712543 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,3,1872919])
    ⟨p2,p3,p3,p1872919,True.intro⟩ (by decide +kernel)

theorem p33718603 : Nat.Prime 33718603 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,151,37217])
    ⟨p2,p3,p151,p37217,True.intro⟩ (by decide +kernel)

theorem p33721411 : Nat.Prime 33721411 :=
  prime_packet (g:=11) (width:=27) (qs:=[2,3,5,61,18427])
    ⟨p2,p3,p5,p61,p18427,True.intro⟩ (by decide +kernel)

theorem p33725509 : Nat.Prime 33725509 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,47,59797])
    ⟨p2,p2,p3,p47,p59797,True.intro⟩ (by decide +kernel)

theorem p33745291 : Nat.Prime 33745291 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,5,281,4003])
    ⟨p2,p3,p5,p281,p4003,True.intro⟩ (by decide +kernel)

theorem p33778169 : Nat.Prime 33778169 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,23,183577])
    ⟨p2,p2,p2,p23,p183577,True.intro⟩ (by decide +kernel)

theorem p33787921 : Nat.Prime 33787921 :=
  prime_packet (g:=7) (width:=27) (qs:=[2,2,2,2,3,5,23,6121])
    ⟨p2,p2,p2,p2,p3,p5,p23,p6121,True.intro⟩ (by decide +kernel)

theorem p33790087 : Nat.Prime 33790087 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,3,11,47,3631])
    ⟨p2,p3,p3,p11,p47,p3631,True.intro⟩ (by decide +kernel)

theorem p33793273 : Nat.Prime 33793273 :=
  prime_packet (g:=10) (width:=27) (qs:=[2,2,2,3,3,469351])
    ⟨p2,p2,p2,p3,p3,p469351,True.intro⟩ (by decide +kernel)

theorem p33794069 : Nat.Prime 33794069 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,7,11,109721])
    ⟨p2,p2,p7,p11,p109721,True.intro⟩ (by decide +kernel)

theorem p33855373 : Nat.Prime 33855373 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,2,3,3,211,4457])
    ⟨p2,p2,p3,p3,p211,p4457,True.intro⟩ (by decide +kernel)

theorem p33863899 : Nat.Prime 33863899 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,17,331999])
    ⟨p2,p3,p17,p331999,True.intro⟩ (by decide +kernel)

theorem p33970949 : Nat.Prime 33970949 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,11,29,79,337])
    ⟨p2,p2,p11,p29,p79,p337,True.intro⟩ (by decide +kernel)

theorem p33996559 : Nat.Prime 33996559 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,5666093])
    ⟨p2,p3,p5666093,True.intro⟩ (by decide +kernel)

theorem p34006279 : Nat.Prime 34006279 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,3,331,17123])
    ⟨p2,p3,p331,p17123,True.intro⟩ (by decide +kernel)

theorem p34100321 : Nat.Prime 34100321 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,2,5,67,3181])
    ⟨p2,p2,p2,p2,p2,p5,p67,p3181,True.intro⟩ (by decide +kernel)

theorem p34230907 : Nat.Prime 34230907 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,3,1901717])
    ⟨p2,p3,p3,p1901717,True.intro⟩ (by decide +kernel)

theorem p34241941 : Nat.Prime 34241941 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,3,3,3,5,23,919])
    ⟨p2,p2,p3,p3,p3,p3,p5,p23,p919,True.intro⟩ (by decide +kernel)

theorem p34361869 : Nat.Prime 34361869 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,29,293,337])
    ⟨p2,p2,p3,p29,p293,p337,True.intro⟩ (by decide +kernel)

theorem p34381541 : Nat.Prime 34381541 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,5,73,23549])
    ⟨p2,p2,p5,p73,p23549,True.intro⟩ (by decide +kernel)

theorem p34462861 : Nat.Prime 34462861 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,5,613,937])
    ⟨p2,p2,p3,p5,p613,p937,True.intro⟩ (by decide +kernel)

theorem p34491497 : Nat.Prime 34491497 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,13,41,8089])
    ⟨p2,p2,p2,p13,p41,p8089,True.intro⟩ (by decide +kernel)

theorem p34499501 : Nat.Prime 34499501 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,5,5,5,7,9857])
    ⟨p2,p2,p5,p5,p5,p7,p9857,True.intro⟩ (by decide +kernel)

theorem p34528201 : Nat.Prime 34528201 :=
  prime_packet (g:=17) (width:=27) (qs:=[2,2,2,3,5,5,7,8221])
    ⟨p2,p2,p2,p3,p5,p5,p7,p8221,True.intro⟩ (by decide +kernel)

theorem p34565647 : Nat.Prime 34565647 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,53,73,1489])
    ⟨p2,p3,p53,p73,p1489,True.intro⟩ (by decide +kernel)

theorem p34592633 : Nat.Prime 34592633 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,37,116867])
    ⟨p2,p2,p2,p37,p116867,True.intro⟩ (by decide +kernel)

theorem p34638371 : Nat.Prime 34638371 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,5,13,266449])
    ⟨p2,p5,p13,p266449,True.intro⟩ (by decide +kernel)

theorem p34666703 : Nat.Prime 34666703 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,7,643,3851])
    ⟨p2,p7,p643,p3851,True.intro⟩ (by decide +kernel)

theorem p34726667 : Nat.Prime 34726667 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,13,1335641])
    ⟨p2,p13,p1335641,True.intro⟩ (by decide +kernel)

theorem p34821539 : Nat.Prime 34821539 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,17410769])
    ⟨p2,p17410769,True.intro⟩ (by decide +kernel)

theorem p34837409 : Nat.Prime 34837409 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,2,1088669])
    ⟨p2,p2,p2,p2,p2,p1088669,True.intro⟩ (by decide +kernel)

theorem p34896403 : Nat.Prime 34896403 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,3,37,151,347])
    ⟨p2,p3,p3,p37,p151,p347,True.intro⟩ (by decide +kernel)

theorem p34995923 : Nat.Prime 34995923 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,13,1345997])
    ⟨p2,p13,p1345997,True.intro⟩ (by decide +kernel)

theorem p35052217 : Nat.Prime 35052217 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,2,2,3,433,3373])
    ⟨p2,p2,p2,p3,p433,p3373,True.intro⟩ (by decide +kernel)

theorem p35160071 : Nat.Prime 35160071 :=
  prime_packet (g:=7) (width:=27) (qs:=[2,5,11,19,16823])
    ⟨p2,p5,p11,p19,p16823,True.intro⟩ (by decide +kernel)

theorem p35175817 : Nat.Prime 35175817 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,2,2,3,3,3,13,12527])
    ⟨p2,p2,p2,p3,p3,p3,p13,p12527,True.intro⟩ (by decide +kernel)

theorem p35326651 : Nat.Prime 35326651 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,5,5,43,5477])
    ⟨p2,p3,p5,p5,p43,p5477,True.intro⟩ (by decide +kernel)

theorem p35386343 : Nat.Prime 35386343 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,139,127289])
    ⟨p2,p139,p127289,True.intro⟩ (by decide +kernel)

theorem p35392163 : Nat.Prime 35392163 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,13,313,4349])
    ⟨p2,p13,p313,p4349,True.intro⟩ (by decide +kernel)

theorem p35438959 : Nat.Prime 35438959 :=
  prime_packet (g:=15) (width:=27) (qs:=[2,3,3,3,3,283,773])
    ⟨p2,p3,p3,p3,p3,p283,p773,True.intro⟩ (by decide +kernel)

theorem p35488093 : Nat.Prime 35488093 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,2,3,61,48481])
    ⟨p2,p2,p3,p61,p48481,True.intro⟩ (by decide +kernel)

theorem p35536379 : Nat.Prime 35536379 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,127,139907])
    ⟨p2,p127,p139907,True.intro⟩ (by decide +kernel)

theorem p35569931 : Nat.Prime 35569931 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,5,11,191,1693])
    ⟨p2,p5,p11,p191,p1693,True.intro⟩ (by decide +kernel)

theorem p35739757 : Nat.Prime 35739757 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,2,3,3,13,76367])
    ⟨p2,p2,p3,p3,p13,p76367,True.intro⟩ (by decide +kernel)

theorem p35829811 : Nat.Prime 35829811 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,3,3,5,131,1013])
    ⟨p2,p3,p3,p3,p5,p131,p1013,True.intro⟩ (by decide +kernel)

theorem p35834831 : Nat.Prime 35834831 :=
  prime_packet (g:=13) (width:=27) (qs:=[2,5,59,60737])
    ⟨p2,p5,p59,p60737,True.intro⟩ (by decide +kernel)

theorem p35873741 : Nat.Prime 35873741 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,5,7,17,15073])
    ⟨p2,p2,p5,p7,p17,p15073,True.intro⟩ (by decide +kernel)

theorem p36051877 : Nat.Prime 36051877 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,3,7,143063])
    ⟨p2,p2,p3,p3,p7,p143063,True.intro⟩ (by decide +kernel)

theorem p36296587 : Nat.Prime 36296587 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,3,3,3,61,3673])
    ⟨p2,p3,p3,p3,p3,p61,p3673,True.intro⟩ (by decide +kernel)

theorem p36335459 : Nat.Prime 36335459 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,73,191,1303])
    ⟨p2,p73,p191,p1303,True.intro⟩ (by decide +kernel)

theorem p36364781 : Nat.Prime 36364781 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,5,71,25609])
    ⟨p2,p2,p5,p71,p25609,True.intro⟩ (by decide +kernel)

theorem p36429629 : Nat.Prime 36429629 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,73,124759])
    ⟨p2,p2,p73,p124759,True.intro⟩ (by decide +kernel)

theorem p36463369 : Nat.Prime 36463369 :=
  prime_packet (g:=7) (width:=27) (qs:=[2,2,2,3,17,89371])
    ⟨p2,p2,p2,p3,p17,p89371,True.intro⟩ (by decide +kernel)

theorem p36543083 : Nat.Prime 36543083 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3373,5417])
    ⟨p2,p3373,p5417,True.intro⟩ (by decide +kernel)

theorem p36590039 : Nat.Prime 36590039 :=
  prime_packet (g:=13) (width:=27) (qs:=[2,277,66047])
    ⟨p2,p277,p66047,True.intro⟩ (by decide +kernel)

theorem p36652673 : Nat.Prime 36652673 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,2,2,2,2,2,2,7,19,2153])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p19,p2153,True.intro⟩ (by decide +kernel)

theorem p36659083 : Nat.Prime 36659083 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,37,37,4463])
    ⟨p2,p3,p37,p37,p4463,True.intro⟩ (by decide +kernel)

theorem p36717341 : Nat.Prime 36717341 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,5,11,47,53,67])
    ⟨p2,p2,p5,p11,p47,p53,p67,True.intro⟩ (by decide +kernel)

theorem p36770791 : Nat.Prime 36770791 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,3,5,7,23,23,331])
    ⟨p2,p3,p5,p7,p23,p23,p331,True.intro⟩ (by decide +kernel)

theorem p36811871 : Nat.Prime 36811871 :=
  prime_packet (g:=13) (width:=27) (qs:=[2,5,43,59,1451])
    ⟨p2,p5,p43,p59,p1451,True.intro⟩ (by decide +kernel)

theorem p36826583 : Nat.Prime 36826583 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,13,233,6079])
    ⟨p2,p13,p233,p6079,True.intro⟩ (by decide +kernel)

theorem p36842951 : Nat.Prime 36842951 :=
  prime_packet (g:=13) (width:=27) (qs:=[2,5,5,53,13903])
    ⟨p2,p5,p5,p53,p13903,True.intro⟩ (by decide +kernel)

theorem p36908947 : Nat.Prime 36908947 :=
  prime_packet (g:=38) (width:=27) (qs:=[2,3,3,3,3,73,3121])
    ⟨p2,p3,p3,p3,p3,p73,p3121,True.intro⟩ (by decide +kernel)

theorem p36951137 : Nat.Prime 36951137 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,2,1154723])
    ⟨p2,p2,p2,p2,p2,p1154723,True.intro⟩ (by decide +kernel)

theorem p36986519 : Nat.Prime 36986519 :=
  prime_packet (g:=11) (width:=27) (qs:=[2,18493259])
    ⟨p2,p18493259,True.intro⟩ (by decide +kernel)

theorem p37044353 : Nat.Prime 37044353 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,2,2,2,23,12583])
    ⟨p2,p2,p2,p2,p2,p2,p2,p23,p12583,True.intro⟩ (by decide +kernel)

theorem p37066759 : Nat.Prime 37066759 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,19,19,109,157])
    ⟨p2,p3,p19,p19,p109,p157,True.intro⟩ (by decide +kernel)

theorem p37082347 : Nat.Prime 37082347 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,7,882913])
    ⟨p2,p3,p7,p882913,True.intro⟩ (by decide +kernel)

theorem p37304291 : Nat.Prime 37304291 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,5,17,219437])
    ⟨p2,p5,p17,p219437,True.intro⟩ (by decide +kernel)

theorem p37388737 : Nat.Prime 37388737 :=
  prime_packet (g:=15) (width:=27) (qs:=[2,2,2,2,2,2,3,3,3,7,11,281])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p7,p11,p281,True.intro⟩ (by decide +kernel)

theorem p37564517 : Nat.Prime 37564517 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,11,853739])
    ⟨p2,p2,p11,p853739,True.intro⟩ (by decide +kernel)

theorem p37601911 : Nat.Prime 37601911 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,3,3,5,53,7883])
    ⟨p2,p3,p3,p5,p53,p7883,True.intro⟩ (by decide +kernel)

theorem p37615889 : Nat.Prime 37615889 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,2350993])
    ⟨p2,p2,p2,p2,p2350993,True.intro⟩ (by decide +kernel)

theorem p37637147 : Nat.Prime 37637147 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,18818573])
    ⟨p2,p18818573,True.intro⟩ (by decide +kernel)

theorem p37662371 : Nat.Prime 37662371 :=
  prime_packet (g:=13) (width:=27) (qs:=[2,5,19,198223])
    ⟨p2,p5,p19,p198223,True.intro⟩ (by decide +kernel)

theorem p37697981 : Nat.Prime 37697981 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,5,229,8231])
    ⟨p2,p2,p5,p229,p8231,True.intro⟩ (by decide +kernel)

theorem p37745671 : Nat.Prime 37745671 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,3,5,127,9907])
    ⟨p2,p3,p5,p127,p9907,True.intro⟩ (by decide +kernel)

theorem p37929809 : Nat.Prime 37929809 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,7,338659])
    ⟨p2,p2,p2,p2,p7,p338659,True.intro⟩ (by decide +kernel)

theorem p38006389 : Nat.Prime 38006389 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,3,3,7,50273])
    ⟨p2,p2,p3,p3,p3,p7,p50273,True.intro⟩ (by decide +kernel)

theorem p38096423 : Nat.Prime 38096423 :=
  prime_packet (g:=7) (width:=27) (qs:=[2,7,7,13,17,1759])
    ⟨p2,p7,p7,p13,p17,p1759,True.intro⟩ (by decide +kernel)

theorem p38100001 : Nat.Prime 38100001 :=
  prime_packet (g:=41) (width:=27) (qs:=[2,2,2,2,2,3,5,5,5,5,5,127])
    ⟨p2,p2,p2,p2,p2,p3,p5,p5,p5,p5,p5,p127,True.intro⟩ (by decide +kernel)

theorem p38164603 : Nat.Prime 38164603 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,7,227,4003])
    ⟨p2,p3,p7,p227,p4003,True.intro⟩ (by decide +kernel)

theorem p38220517 : Nat.Prime 38220517 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,2,3,3,79,89,151])
    ⟨p2,p2,p3,p3,p79,p89,p151,True.intro⟩ (by decide +kernel)

theorem p38266997 : Nat.Prime 38266997 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,277,34537])
    ⟨p2,p2,p277,p34537,True.intro⟩ (by decide +kernel)

theorem p38273159 : Nat.Prime 38273159 :=
  prime_packet (g:=13) (width:=27) (qs:=[2,7,11,31,8017])
    ⟨p2,p7,p11,p31,p8017,True.intro⟩ (by decide +kernel)

theorem p38352133 : Nat.Prime 38352133 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,3,7,13,23,509])
    ⟨p2,p2,p3,p3,p7,p13,p23,p509,True.intro⟩ (by decide +kernel)

theorem p38352817 : Nat.Prime 38352817 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,2,2,2,3,3,17,15667])
    ⟨p2,p2,p2,p2,p3,p3,p17,p15667,True.intro⟩ (by decide +kernel)

theorem p38369081 : Nat.Prime 38369081 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,5,959227])
    ⟨p2,p2,p2,p5,p959227,True.intro⟩ (by decide +kernel)

theorem p38411953 : Nat.Prime 38411953 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,2,2,2,3,617,1297])
    ⟨p2,p2,p2,p2,p3,p617,p1297,True.intro⟩ (by decide +kernel)

theorem p38426233 : Nat.Prime 38426233 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,2,2,3,13,79,1559])
    ⟨p2,p2,p2,p3,p13,p79,p1559,True.intro⟩ (by decide +kernel)

theorem p38443253 : Nat.Prime 38443253 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,9610813])
    ⟨p2,p2,p9610813,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
