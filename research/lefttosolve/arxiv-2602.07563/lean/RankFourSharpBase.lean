import RankFourTableIdentity

noncomputable section

open scoped BigOperators

namespace WastlundRankFourSharpBase

def base00 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 11664
  | 1 => (-164592)
  | 2 => 946080
  | 3 => (-2857248)
  | 4 => 4852224
  | 5 => (-4478976)
  | 6 => 1769472
  | _ => 0

def base01 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 34992
  | 1 => (-483624)
  | 2 => 2723328
  | 3 => (-8053344)
  | 4 => 13358592
  | 5 => (-11980800)
  | 6 => 4571136
  | _ => 0

def base02 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 41796
  | 1 => (-563688)
  | 2 => 3097080
  | 3 => (-8926392)
  | 4 => 14379936
  | 5 => (-12434304)
  | 6 => 4534272
  | _ => 0

def base03 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 25704
  | 1 => (-337464)
  | 2 => 1804344
  | 3 => (-5052504)
  | 4 => 7872240
  | 5 => (-6527040)
  | 6 => 2257920
  | _ => 0

def base04 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 8640
  | 1 => (-110232)
  | 2 => 572484
  | 3 => (-1553736)
  | 4 => 2334096
  | 5 => (-1848384)
  | 6 => 603648
  | _ => 0

def base05 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 1512
  | 1 => (-18720)
  | 2 => 94296
  | 3 => (-247560)
  | 4 => 357648
  | 5 => (-269760)
  | 6 => 82944
  | _ => 0

def base06 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 108
  | 1 => (-1296)
  | 2 => 6324
  | 3 => (-16032)
  | 4 => 22224
  | 5 => (-15936)
  | 6 => 4608
  | _ => 0

def base10 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 34992
  | 1 => (-483624)
  | 2 => 2723328
  | 3 => (-8053344)
  | 4 => 13358592
  | 5 => (-11980800)
  | 6 => 4571136
  | _ => 0

def base11 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 104976
  | 1 => (-1420560)
  | 2 => 7832772
  | 3 => (-22667520)
  | 4 => 36712992
  | 5 => (-32004096)
  | 6 => 11808768
  | _ => 0

def base12 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 125388
  | 1 => (-1655070)
  | 2 => 8898894
  | 3 => (-25082380)
  | 4 => 39434840
  | 5 => (-33159424)
  | 6 => 11713536
  | _ => 0

def base13 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 77112
  | 1 => (-990408)
  | 2 => 5178674
  | 3 => (-14170174)
  | 4 => 21536860
  | 5 => (-17373440)
  | 6 => 5832960
  | _ => 0

def base14 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 25920
  | 1 => (-323364)
  | 2 => 1641106
  | 3 => (-4348690)
  | 4 => 6369588
  | 5 => (-4910400)
  | 6 => 1559424
  | _ => 0

def base15 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 4536
  | 1 => (-54888)
  | 2 => 269962
  | 3 => (-691394)
  | 4 => 973508
  | 5 => (-715264)
  | 6 => 214272
  | _ => 0

def base16 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 324
  | 1 => (-3798)
  | 2 => 18080
  | 3 => (-44674)
  | 4 => 60340
  | 5 => (-42176)
  | 6 => 11904
  | _ => 0

def base20 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 41796
  | 1 => (-563688)
  | 2 => 3097080
  | 3 => (-8926392)
  | 4 => 14379936
  | 5 => (-12434304)
  | 6 => 4534272
  | _ => 0

def base21 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 125388
  | 1 => (-1655070)
  | 2 => 8898894
  | 3 => (-25082380)
  | 4 => 39434840
  | 5 => (-33159424)
  | 6 => 11713536
  | _ => 0

def base22 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 149769
  | 1 => (-1927381)
  | 2 => 10097971
  | 3 => (-27697074)
  | 4 => 42245996
  | 5 => (-34283672)
  | 6 => 11619072
  | _ => 0

def base23 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 92106
  | 1 => (-1152764)
  | 2 => 5868569
  | 3 => (-15611055)
  | 4 => 23003940
  | 5 => (-17920020)
  | 6 => 5785920
  | _ => 0

def base24 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 30960
  | 1 => (-376166)
  | 2 => 1857024
  | 3 => (-4778943)
  | 4 => 6782304
  | 5 => (-5052436)
  | 6 => 1546848
  | _ => 0

def base25 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 5418
  | 1 => (-63814)
  | 2 => 305005
  | 3 => (-757805)
  | 4 => 1033300
  | 5 => (-734156)
  | 6 => 212544
  | _ => 0

def base26 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 387
  | 1 => (-4413)
  | 2 => 20393
  | 3 => (-48831)
  | 4 => 63844
  | 5 => (-43188)
  | 6 => 11808
  | _ => 0

def base30 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 25704
  | 1 => (-337464)
  | 2 => 1804344
  | 3 => (-5052504)
  | 4 => 7872240
  | 5 => (-6527040)
  | 6 => 2257920
  | _ => 0

def base31 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 77112
  | 1 => (-990408)
  | 2 => 5178674
  | 3 => (-14170174)
  | 4 => 21536860
  | 5 => (-17373440)
  | 6 => 5832960
  | _ => 0

def base32 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 92106
  | 1 => (-1152764)
  | 2 => 5868569
  | 3 => (-15611055)
  | 4 => 23003940
  | 5 => (-17920020)
  | 6 => 5785920
  | _ => 0

def base33 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 56644
  | 1 => (-689077)
  | 2 => 3405487
  | 3 => (-8776143)
  | 4 => 12484875
  | 5 => (-9341950)
  | 6 => 2881200
  | _ => 0

def base34 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 19040
  | 1 => (-224723)
  | 2 => 1075878
  | 3 => (-2679144)
  | 4 => 3668135
  | 5 => (-2626610)
  | 6 => 770280
  | _ => 0

def base35 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 3332
  | 1 => (-38099)
  | 2 => 176403
  | 3 => (-423599)
  | 4 => 556865
  | 5 => (-380610)
  | 6 => 105840
  | _ => 0

def base36 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 238
  | 1 => (-2633)
  | 2 => 11773
  | 3 => (-27213)
  | 4 => 34285
  | 5 => (-22330)
  | 6 => 5880
  | _ => 0

def base40 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 8640
  | 1 => (-110232)
  | 2 => 572484
  | 3 => (-1553736)
  | 4 => 2334096
  | 5 => (-1848384)
  | 6 => 603648
  | _ => 0

def base41 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 25920
  | 1 => (-323364)
  | 2 => 1641106
  | 3 => (-4348690)
  | 4 => 6369588
  | 5 => (-4910400)
  | 6 => 1559424
  | _ => 0

def base42 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 30960
  | 1 => (-376166)
  | 2 => 1857024
  | 3 => (-4778943)
  | 4 => 6782304
  | 5 => (-5052436)
  | 6 => 1546848
  | _ => 0

def base43 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 19040
  | 1 => (-224723)
  | 2 => 1075878
  | 3 => (-2679144)
  | 4 => 3668135
  | 5 => (-2626610)
  | 6 => 770280
  | _ => 0

def base44 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 6400
  | 1 => (-73241)
  | 2 => 339309
  | 3 => (-815458)
  | 4 => 1073759
  | 5 => (-736356)
  | 6 => 205932
  | _ => 0

def base45 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 1120
  | 1 => (-12409)
  | 2 => 55532
  | 3 => (-128534)
  | 4 => 162397
  | 5 => (-106390)
  | 6 => 28296
  | _ => 0

def base46 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 80
  | 1 => (-857)
  | 2 => 3699
  | 3 => (-8231)
  | 4 => 9961
  | 5 => (-6224)
  | 6 => 1572
  | _ => 0

def base50 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 1512
  | 1 => (-18720)
  | 2 => 94296
  | 3 => (-247560)
  | 4 => 357648
  | 5 => (-269760)
  | 6 => 82944
  | _ => 0

def base51 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 4536
  | 1 => (-54888)
  | 2 => 269962
  | 3 => (-691394)
  | 4 => 973508
  | 5 => (-715264)
  | 6 => 214272
  | _ => 0

def base52 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 5418
  | 1 => (-63814)
  | 2 => 305005
  | 3 => (-757805)
  | 4 => 1033300
  | 5 => (-734156)
  | 6 => 212544
  | _ => 0

def base53 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 3332
  | 1 => (-38099)
  | 2 => 176403
  | 3 => (-423599)
  | 4 => 556865
  | 5 => (-380610)
  | 6 => 105840
  | _ => 0

def base54 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 1120
  | 1 => (-12409)
  | 2 => 55532
  | 3 => (-128534)
  | 4 => 162397
  | 5 => (-106390)
  | 6 => 28296
  | _ => 0

def base55 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 196
  | 1 => (-2101)
  | 2 => 9071
  | 3 => (-20195)
  | 4 => 24467
  | 5 => (-15326)
  | 6 => 3888
  | _ => 0

def base56 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 14
  | 1 => (-145)
  | 2 => 603
  | 3 => (-1289)
  | 4 => 1495
  | 5 => (-894)
  | 6 => 216
  | _ => 0

def base60 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 108
  | 1 => (-1296)
  | 2 => 6324
  | 3 => (-16032)
  | 4 => 22224
  | 5 => (-15936)
  | 6 => 4608
  | _ => 0

def base61 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 324
  | 1 => (-3798)
  | 2 => 18080
  | 3 => (-44674)
  | 4 => 60340
  | 5 => (-42176)
  | 6 => 11904
  | _ => 0

def base62 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 387
  | 1 => (-4413)
  | 2 => 20393
  | 3 => (-48831)
  | 4 => 63844
  | 5 => (-43188)
  | 6 => 11808
  | _ => 0

def base63 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 238
  | 1 => (-2633)
  | 2 => 11773
  | 3 => (-27213)
  | 4 => 34285
  | 5 => (-22330)
  | 6 => 5880
  | _ => 0

def base64 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 80
  | 1 => (-857)
  | 2 => 3699
  | 3 => (-8231)
  | 4 => 9961
  | 5 => (-6224)
  | 6 => 1572
  | _ => 0

def base65 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 14
  | 1 => (-145)
  | 2 => 603
  | 3 => (-1289)
  | 4 => 1495
  | 5 => (-894)
  | 6 => 216
  | _ => 0

def base66 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 1
  | 1 => (-10)
  | 2 => 40
  | 3 => (-82)
  | 4 => 91
  | 5 => (-52)
  | 6 => 12
  | _ => 0

def baser0 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => base00 k
  | 1 => base01 k
  | 2 => base02 k
  | 3 => base03 k
  | 4 => base04 k
  | 5 => base05 k
  | 6 => base06 k
  | _ => 0

def baser1 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => base10 k
  | 1 => base11 k
  | 2 => base12 k
  | 3 => base13 k
  | 4 => base14 k
  | 5 => base15 k
  | 6 => base16 k
  | _ => 0

def baser2 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => base20 k
  | 1 => base21 k
  | 2 => base22 k
  | 3 => base23 k
  | 4 => base24 k
  | 5 => base25 k
  | 6 => base26 k
  | _ => 0

def baser3 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => base30 k
  | 1 => base31 k
  | 2 => base32 k
  | 3 => base33 k
  | 4 => base34 k
  | 5 => base35 k
  | 6 => base36 k
  | _ => 0

def baser4 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => base40 k
  | 1 => base41 k
  | 2 => base42 k
  | 3 => base43 k
  | 4 => base44 k
  | 5 => base45 k
  | 6 => base46 k
  | _ => 0

def baser5 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => base50 k
  | 1 => base51 k
  | 2 => base52 k
  | 3 => base53 k
  | 4 => base54 k
  | 5 => base55 k
  | 6 => base56 k
  | _ => 0

def baser6 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => base60 k
  | 1 => base61 k
  | 2 => base62 k
  | 3 => base63 k
  | 4 => base64 k
  | 5 => base65 k
  | 6 => base66 k
  | _ => 0

def base (i j k : Fin 7) : ℤ :=
  match i.val with
  | 0 => baser0 j k
  | 1 => baser1 j k
  | 2 => baser2 j k
  | 3 => baser3 j k
  | 4 => baser4 j k
  | 5 => baser5 j k
  | 6 => baser6 j k
  | _ => 0

def column (p : Fin 7 × Fin 7) (A B : ℂ) : ℂ :=
  ∑ k : Fin 7, (base p.1 p.2 k : ℂ) * A^k.val * B^(6-k.val)

def expanded (X Y A B : ℂ) : ℂ :=
  ∑ p : Fin 7 × Fin 7, X^p.1.val * Y^p.2.val * column p A B

/- Homogeneous numerator after factoring the positive (mn)^4. -/
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 32000 in
theorem base_identity (X Y A B : ℂ) :
    WastlundRankFourTableIdentity.hom (X+4) (Y+4) (((X+4)*(Y+4))*A) B =
      ((X+4)*(Y+4))^4 * expanded X Y A B := by
  unfold WastlundRankFourTableIdentity.hom WastlundRankFourFormula.falling
    WastlundRankFourFormula.g2 WastlundRankFourFormula.g3 WastlundRankFourFormula.g4
  norm_num [expanded, column, Fintype.sum_prod_type, Fin.sum_univ_succ, base, baser0, baser1, baser2, baser3, baser4, baser5, baser6, base00, base01, base02, base03, base04, base05, base06, base10, base11, base12, base13, base14, base15, base16, base20, base21, base22, base23, base24, base25, base26, base30, base31, base32, base33, base34, base35, base36, base40, base41, base42, base43, base44, base45, base46, base50, base51, base52, base53, base54, base55, base56, base60, base61, base62, base63, base64, base65, base66] <;> ring

end WastlundRankFourSharpBase
