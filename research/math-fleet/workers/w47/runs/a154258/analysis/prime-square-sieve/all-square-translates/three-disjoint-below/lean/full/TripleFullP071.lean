import AllSquareTriples
import TripleFullP000
import TripleFullP028
import TripleFullP001
import TripleFullP006
import TripleFullP035
import TripleFullP017
import TripleFullP055
import TripleFullP050
import TripleFullP033
import TripleFullP002
import TripleFullP010
import TripleFullP003
import TripleFullP039
import TripleFullP044
import TripleFullP063
import TripleFullP007
import TripleFullP016
import TripleFullP064
import TripleFullP024
import TripleFullP009
import TripleFullP020
import TripleFullP029
import TripleFullP019
import TripleFullP008
import TripleFullP038
import TripleFullP014
import TripleFullP018
import TripleFullP012
import TripleFullP025
import TripleFullP011
import TripleFullP013
import TripleFullP004
import TripleFullP026
import TripleFullP015
import TripleFullP021
import TripleFullP042
import TripleFullP023
import TripleFullP056

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p1186231 : Nat.Prime 1186231 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,3,5,39541])
    ⟨p2,p3,p5,p39541,True.intro⟩ (by decide +kernel)

theorem p1186403 : Nat.Prime 1186403 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,7,83,1021])
    ⟨p2,p7,p83,p1021,True.intro⟩ (by decide +kernel)

theorem p1188409 : Nat.Prime 1188409 :=
  prime_packet (g:=14) (width:=22) (qs:=[2,2,2,3,13,13,293])
    ⟨p2,p2,p2,p3,p13,p13,p293,True.intro⟩ (by decide +kernel)

theorem p1189763 : Nat.Prime 1189763 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,7,17,4999])
    ⟨p2,p7,p17,p4999,True.intro⟩ (by decide +kernel)

theorem p1191079 : Nat.Prime 1191079 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,3,3,7,23,137])
    ⟨p2,p3,p3,p3,p7,p23,p137,True.intro⟩ (by decide +kernel)

theorem p1191439 : Nat.Prime 1191439 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,3,66191])
    ⟨p2,p3,p3,p66191,True.intro⟩ (by decide +kernel)

theorem p1193399 : Nat.Prime 1193399 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,37,16127])
    ⟨p2,p37,p16127,True.intro⟩ (by decide +kernel)

theorem p1195681 : Nat.Prime 1195681 :=
  prime_packet (g:=17) (width:=22) (qs:=[2,2,2,2,2,3,5,47,53])
    ⟨p2,p2,p2,p2,p2,p3,p5,p47,p53,True.intro⟩ (by decide +kernel)

theorem p1195837 : Nat.Prime 1195837 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,227,439])
    ⟨p2,p2,p3,p227,p439,True.intro⟩ (by decide +kernel)

theorem p1197821 : Nat.Prime 1197821 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,5,13,17,271])
    ⟨p2,p2,p5,p13,p17,p271,True.intro⟩ (by decide +kernel)

theorem p1199629 : Nat.Prime 1199629 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,3,3,47,709])
    ⟨p2,p2,p3,p3,p47,p709,True.intro⟩ (by decide +kernel)

theorem p1200917 : Nat.Prime 1200917 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,300229])
    ⟨p2,p2,p300229,True.intro⟩ (by decide +kernel)

theorem p1203121 : Nat.Prime 1203121 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,2,2,2,3,3,3,5,557])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p557,True.intro⟩ (by decide +kernel)

theorem p1205563 : Nat.Prime 1205563 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,200927])
    ⟨p2,p3,p200927,True.intro⟩ (by decide +kernel)

theorem p1206701 : Nat.Prime 1206701 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,5,5,11,1097])
    ⟨p2,p2,p5,p5,p11,p1097,True.intro⟩ (by decide +kernel)

theorem p1206841 : Nat.Prime 1206841 :=
  prime_packet (g:=14) (width:=22) (qs:=[2,2,2,3,5,89,113])
    ⟨p2,p2,p2,p3,p5,p89,p113,True.intro⟩ (by decide +kernel)

theorem p1208219 : Nat.Prime 1208219 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,11,54919])
    ⟨p2,p11,p54919,True.intro⟩ (by decide +kernel)

theorem p1209491 : Nat.Prime 1209491 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,5,79,1531])
    ⟨p2,p5,p79,p1531,True.intro⟩ (by decide +kernel)

theorem p1210351 : Nat.Prime 1210351 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,5,5,8069])
    ⟨p2,p3,p5,p5,p8069,True.intro⟩ (by decide +kernel)

theorem p1210939 : Nat.Prime 1210939 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,201823])
    ⟨p2,p3,p201823,True.intro⟩ (by decide +kernel)

theorem p1211501 : Nat.Prime 1211501 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,5,5,5,2423])
    ⟨p2,p2,p5,p5,p5,p2423,True.intro⟩ (by decide +kernel)

theorem p1212293 : Nat.Prime 1212293 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,303073])
    ⟨p2,p2,p303073,True.intro⟩ (by decide +kernel)

theorem p1212301 : Nat.Prime 1212301 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,2,3,3,3,5,5,449])
    ⟨p2,p2,p3,p3,p3,p5,p5,p449,True.intro⟩ (by decide +kernel)

theorem p1213763 : Nat.Prime 1213763 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,11,55171])
    ⟨p2,p11,p55171,True.intro⟩ (by decide +kernel)

theorem p1214963 : Nat.Prime 1214963 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,7,86783])
    ⟨p2,p7,p86783,True.intro⟩ (by decide +kernel)

theorem p1216903 : Nat.Prime 1216903 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,202817])
    ⟨p2,p3,p202817,True.intro⟩ (by decide +kernel)

theorem p1218281 : Nat.Prime 1218281 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,5,7,19,229])
    ⟨p2,p2,p2,p5,p7,p19,p229,True.intro⟩ (by decide +kernel)

theorem p1219091 : Nat.Prime 1219091 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,5,121909])
    ⟨p2,p5,p121909,True.intro⟩ (by decide +kernel)

theorem p1220327 : Nat.Prime 1220327 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,610163])
    ⟨p2,p610163,True.intro⟩ (by decide +kernel)

theorem p1221299 : Nat.Prime 1221299 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,13,107,439])
    ⟨p2,p13,p107,p439,True.intro⟩ (by decide +kernel)

theorem p1221917 : Nat.Prime 1221917 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,305479])
    ⟨p2,p2,p305479,True.intro⟩ (by decide +kernel)

theorem p1225459 : Nat.Prime 1225459 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,13,5237])
    ⟨p2,p3,p3,p13,p5237,True.intro⟩ (by decide +kernel)

theorem p1225589 : Nat.Prime 1225589 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,7,7,13,13,37])
    ⟨p2,p2,p7,p7,p13,p13,p37,True.intro⟩ (by decide +kernel)

theorem p1226321 : Nat.Prime 1226321 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,2,2,5,15329])
    ⟨p2,p2,p2,p2,p5,p15329,True.intro⟩ (by decide +kernel)

theorem p1227659 : Nat.Prime 1227659 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,613829])
    ⟨p2,p613829,True.intro⟩ (by decide +kernel)

theorem p1228543 : Nat.Prime 1228543 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,7,29251])
    ⟨p2,p3,p7,p29251,True.intro⟩ (by decide +kernel)

theorem p1231381 : Nat.Prime 1231381 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,3,5,6841])
    ⟨p2,p2,p3,p3,p5,p6841,True.intro⟩ (by decide +kernel)

theorem p1232659 : Nat.Prime 1232659 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,3,3,7,1087])
    ⟨p2,p3,p3,p3,p3,p7,p1087,True.intro⟩ (by decide +kernel)

theorem p1233781 : Nat.Prime 1233781 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,3,5,20563])
    ⟨p2,p2,p3,p5,p20563,True.intro⟩ (by decide +kernel)

theorem p1236811 : Nat.Prime 1236811 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,5,41227])
    ⟨p2,p3,p5,p41227,True.intro⟩ (by decide +kernel)

theorem p1237121 : Nat.Prime 1237121 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,2,2,2,2,2,5,1933])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p1933,True.intro⟩ (by decide +kernel)

theorem p1238051 : Nat.Prime 1238051 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,5,5,11,2251])
    ⟨p2,p5,p5,p11,p2251,True.intro⟩ (by decide +kernel)

theorem p1238693 : Nat.Prime 1238693 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,7,13,41,83])
    ⟨p2,p2,p7,p13,p41,p83,True.intro⟩ (by decide +kernel)

theorem p1238833 : Nat.Prime 1238833 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,3,3,7,1229])
    ⟨p2,p2,p2,p2,p3,p3,p7,p1229,True.intro⟩ (by decide +kernel)

theorem p1239619 : Nat.Prime 1239619 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,206603])
    ⟨p2,p3,p206603,True.intro⟩ (by decide +kernel)

theorem p1240769 : Nat.Prime 1240769 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,2,19387])
    ⟨p2,p2,p2,p2,p2,p2,p19387,True.intro⟩ (by decide +kernel)

theorem p1241467 : Nat.Prime 1241467 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,206911])
    ⟨p2,p3,p206911,True.intro⟩ (by decide +kernel)

theorem p1241659 : Nat.Prime 1241659 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,11,6271])
    ⟨p2,p3,p3,p11,p6271,True.intro⟩ (by decide +kernel)

theorem p1242097 : Nat.Prime 1242097 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,3,113,229])
    ⟨p2,p2,p2,p2,p3,p113,p229,True.intro⟩ (by decide +kernel)

theorem p1242419 : Nat.Prime 1242419 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,29,31,691])
    ⟨p2,p29,p31,p691,True.intro⟩ (by decide +kernel)

theorem p1245767 : Nat.Prime 1245767 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,31,71,283])
    ⟨p2,p31,p71,p283,True.intro⟩ (by decide +kernel)

theorem p1248113 : Nat.Prime 1248113 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,78007])
    ⟨p2,p2,p2,p2,p78007,True.intro⟩ (by decide +kernel)

theorem p1248641 : Nat.Prime 1248641 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,2,2,2,2,2,5,1951])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p1951,True.intro⟩ (by decide +kernel)

theorem p1249531 : Nat.Prime 1249531 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,5,41651])
    ⟨p2,p3,p5,p41651,True.intro⟩ (by decide +kernel)

theorem p1249603 : Nat.Prime 1249603 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,17,12251])
    ⟨p2,p3,p17,p12251,True.intro⟩ (by decide +kernel)

theorem p1252873 : Nat.Prime 1252873 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,3,3,17401])
    ⟨p2,p2,p2,p3,p3,p17401,True.intro⟩ (by decide +kernel)

theorem p1253089 : Nat.Prime 1253089 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,2,2,2,2,3,3,19,229])
    ⟨p2,p2,p2,p2,p2,p3,p3,p19,p229,True.intro⟩ (by decide +kernel)

theorem p1253851 : Nat.Prime 1253851 :=
  prime_packet (g:=12) (width:=22) (qs:=[2,3,5,5,13,643])
    ⟨p2,p3,p5,p5,p13,p643,True.intro⟩ (by decide +kernel)

theorem p1254767 : Nat.Prime 1254767 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,627383])
    ⟨p2,p627383,True.intro⟩ (by decide +kernel)

theorem p1255927 : Nat.Prime 1255927 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,3,7,17,1759])
    ⟨p2,p3,p7,p17,p1759,True.intro⟩ (by decide +kernel)

theorem p1257241 : Nat.Prime 1257241 :=
  prime_packet (g:=14) (width:=22) (qs:=[2,2,2,3,5,10477])
    ⟨p2,p2,p2,p3,p5,p10477,True.intro⟩ (by decide +kernel)

theorem p1257911 : Nat.Prime 1257911 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,5,125791])
    ⟨p2,p5,p125791,True.intro⟩ (by decide +kernel)

theorem p1259081 : Nat.Prime 1259081 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,2,5,31477])
    ⟨p2,p2,p2,p5,p31477,True.intro⟩ (by decide +kernel)

theorem p1259569 : Nat.Prime 1259569 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,2,2,2,3,3,8747])
    ⟨p2,p2,p2,p2,p3,p3,p8747,True.intro⟩ (by decide +kernel)

theorem p1260113 : Nat.Prime 1260113 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,7,11251])
    ⟨p2,p2,p2,p2,p7,p11251,True.intro⟩ (by decide +kernel)

theorem p1260713 : Nat.Prime 1260713 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,59,2671])
    ⟨p2,p2,p2,p59,p2671,True.intro⟩ (by decide +kernel)

theorem p1260899 : Nat.Prime 1260899 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,601,1049])
    ⟨p2,p601,p1049,True.intro⟩ (by decide +kernel)

theorem p1262927 : Nat.Prime 1262927 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,7,7,7,7,263])
    ⟨p2,p7,p7,p7,p7,p263,True.intro⟩ (by decide +kernel)

theorem p1263133 : Nat.Prime 1263133 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,3,13,2699])
    ⟨p2,p2,p3,p3,p13,p2699,True.intro⟩ (by decide +kernel)

theorem p1264897 : Nat.Prime 1264897 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,2,2,2,2,3,3,3,3,61])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p61,True.intro⟩ (by decide +kernel)

theorem p1265987 : Nat.Prime 1265987 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,632993])
    ⟨p2,p632993,True.intro⟩ (by decide +kernel)

theorem p1271927 : Nat.Prime 1271927 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,769,827])
    ⟨p2,p769,p827,True.intro⟩ (by decide +kernel)

theorem p1272629 : Nat.Prime 1272629 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,7,7,43,151])
    ⟨p2,p2,p7,p7,p43,p151,True.intro⟩ (by decide +kernel)

theorem p1272833 : Nat.Prime 1272833 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,2,2,2,2,2,11,113])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p11,p113,True.intro⟩ (by decide +kernel)

theorem p1273199 : Nat.Prime 1273199 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,17,37447])
    ⟨p2,p17,p37447,True.intro⟩ (by decide +kernel)

theorem p1276307 : Nat.Prime 1276307 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,19,33587])
    ⟨p2,p19,p33587,True.intro⟩ (by decide +kernel)

theorem p1278983 : Nat.Prime 1278983 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,639491])
    ⟨p2,p639491,True.intro⟩ (by decide +kernel)

theorem p1286099 : Nat.Prime 1286099 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,11,53,1103])
    ⟨p2,p11,p53,p1103,True.intro⟩ (by decide +kernel)

theorem p1286503 : Nat.Prime 1286503 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,3,7,30631])
    ⟨p2,p3,p7,p30631,True.intro⟩ (by decide +kernel)

theorem p1287347 : Nat.Prime 1287347 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,101,6373])
    ⟨p2,p101,p6373,True.intro⟩ (by decide +kernel)

theorem p1288033 : Nat.Prime 1288033 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,2,2,2,2,3,13417])
    ⟨p2,p2,p2,p2,p2,p3,p13417,True.intro⟩ (by decide +kernel)

theorem p1289077 : Nat.Prime 1289077 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,3,17,71,89])
    ⟨p2,p2,p3,p17,p71,p89,True.intro⟩ (by decide +kernel)

theorem p1289261 : Nat.Prime 1289261 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,5,7,9209])
    ⟨p2,p2,p5,p7,p9209,True.intro⟩ (by decide +kernel)

theorem p1289513 : Nat.Prime 1289513 :=
  prime_packet (g:=17) (width:=22) (qs:=[2,2,2,7,23027])
    ⟨p2,p2,p2,p7,p23027,True.intro⟩ (by decide +kernel)

theorem p1289567 : Nat.Prime 1289567 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,644783])
    ⟨p2,p644783,True.intro⟩ (by decide +kernel)

theorem p1289711 : Nat.Prime 1289711 :=
  prime_packet (g:=11) (width:=22) (qs:=[2,5,128971])
    ⟨p2,p5,p128971,True.intro⟩ (by decide +kernel)

theorem p1293421 : Nat.Prime 1293421 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,5,21557])
    ⟨p2,p2,p3,p5,p21557,True.intro⟩ (by decide +kernel)

theorem p1294301 : Nat.Prime 1294301 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,5,5,7,43,43])
    ⟨p2,p2,p5,p5,p7,p43,p43,True.intro⟩ (by decide +kernel)

theorem p1295783 : Nat.Prime 1295783 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,647891])
    ⟨p2,p647891,True.intro⟩ (by decide +kernel)

theorem p1295881 : Nat.Prime 1295881 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,2,2,3,5,10799])
    ⟨p2,p2,p2,p3,p5,p10799,True.intro⟩ (by decide +kernel)

theorem p1295989 : Nat.Prime 1295989 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,107999])
    ⟨p2,p2,p3,p107999,True.intro⟩ (by decide +kernel)

theorem p1296551 : Nat.Prime 1296551 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,5,5,25931])
    ⟨p2,p5,p5,p25931,True.intro⟩ (by decide +kernel)

theorem p1296557 : Nat.Prime 1296557 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,17,23,829])
    ⟨p2,p2,p17,p23,p829,True.intro⟩ (by decide +kernel)

theorem p1300333 : Nat.Prime 1300333 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,11,9851])
    ⟨p2,p2,p3,p11,p9851,True.intro⟩ (by decide +kernel)

theorem p1303109 : Nat.Prime 1303109 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,325777])
    ⟨p2,p2,p325777,True.intro⟩ (by decide +kernel)

theorem p1308029 : Nat.Prime 1308029 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,327007])
    ⟨p2,p2,p327007,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
