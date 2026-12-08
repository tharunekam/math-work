import PackedWitness
namespace MathFleet.W104.CompositePeriodNext14
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 14 33 2 15 (2^14) = 2 := by decide +kernel

def points0 : List Nat := [14067, 14066, 7065, 7064, 14040, 14041]
def inverse0 : Nat → Nat := invAt [(1,1),(42,6635),(43,2667),(11584,4355),(11585,10153),(11626,7042),(11627,4049)]
theorem witness0 : 6 ≤ diffUnif 14 8000 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 8000 8252 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

def points1 : List Nat := [8156, 8157, 7476, 7477, 1468, 1469]
def inverse1 : Nat → Nat := invAt [(1,1),(744,8997),(745,3039),(6280,264),(6281,6494),(6752,9331),(6753,12302)]
theorem witness1 : 6 ≤ diffUnif 14 7873 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 7873 13402 points1 inverse1
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness1

def points2 : List Nat := [1496, 1497, 941, 940, 4923, 4922]
def inverse2 : Nat → Nat := invAt [(1,1),(1652,941),(1653,15227),(4246,15631),(4247,1352),(5858,16137),(5859,8246)]
theorem witness2 : 6 ≤ diffUnif 14 16001 := by
  have h : (points2).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 16001 15855 points2 inverse2
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness2

def points3 : List Nat := [1988, 1989, 6906, 6907, 3267, 3266]
def inverse3 : Nat → Nat := invAt [(1,1),(2822,10061),(2823,869),(5688,11904),(5689,16169),(7486,14541),(7487,1649)]
theorem witness3 : 6 ≤ diffUnif 14 15874 := by
  have h : (points3).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 15874 16317 points3 inverse3
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness3

def points4 : List Nat := [12475, 12474, 6920, 6921, 802, 803]
def inverse4 : Nat → Nat := invAt [(1,1),(6186,1582),(6187,6022),(11186,11844),(11187,6954),(13208,9454),(13209,14070)]
theorem witness4 : 6 ≤ diffUnif 14 7619 := by
  have h : (points4).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 7619 2625 points4 inverse4
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness4

def points5 : List Nat := [0, 1, 16262, 16263, 574, 575]
def inverse5 : Nat → Nat := invAt [(1,1),(574,10112),(575,8048),(15800,5850),(15801,5520),(16262,3857),(16263,6791)]
theorem witness5 : 6 ≤ diffUnif 14 7492 := by
  have h : (points5).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 7492 1 points5 inverse5
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness5

def points6 : List Nat := [340, 341, 859, 858, 7874, 7875]
def inverse6 : Nat → Nat := invAt [(1,1),(526,13366),(527,7965),(7576,10958),(7577,9124),(8086,4004),(8087,11192)]
theorem witness6 : 6 ≤ diffUnif 14 15620 := by
  have h : (points6).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 15620 5244 points6 inverse6
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness6

def points7 : List Nat := [330, 331, 13423, 13422, 812, 813]
def inverse7 : Nat → Nat := invAt [(1,1),(614,14462),(615,3575),(13604,4936),(13605,14056),(14146,9431),(14147,4903)]
theorem witness7 : 6 ≤ diffUnif 14 15493 := by
  have h : (points7).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 15493 15387 points7 inverse7
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness7

def points8 : List Nat := [11922, 11923, 3159, 3158, 7643, 7642]
def inverse8 : Nat → Nat := invAt [(1,1),(4492,5171),(4493,3711),(8900,10631),(8901,4987),(13128,14497),(13129,4113)]
theorem witness8 : 6 ≤ diffUnif 14 7111 := by
  have h : (points8).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 7111 2371 points8 inverse8
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness8

def points9 : List Nat := [5423, 5422, 7697, 7696, 14911, 14910]
def inverse9 : Nat → Nat := invAt [(1,1),(2878,4389),(2879,11333),(9262,1412),(9263,10482),(12048,5121),(12049,5617)]
theorem witness9 : 6 ≤ diffUnif 14 15112 := by
  have h : (points9).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 15112 8507 points9 inverse9
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness9

def points10 : List Nat := [9019, 9018, 460, 461, 7211, 7210]
def inverse10 : Nat → Nat := invAt [(1,1),(7654,10594),(7655,3665),(8950,4003),(8951,3187),(16144,2877),(16145,10518)]
theorem witness10 : 6 ≤ diffUnif 14 6857 := by
  have h : (points10).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 6857 1546 points10 inverse10
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness10

def points11 : List Nat := [2450, 2451, 2828, 2829, 3835, 3834]
def inverse11 : Nat → Nat := invAt [(1,1),(670,5687),(671,10878),(1526,14520),(1527,3194),(1896,15953),(1897,11996)]
theorem witness11 : 6 ≤ diffUnif 14 6730 := by
  have h : (points11).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 6730 4289 points11 inverse11
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness11

def points12 : List Nat := [6817, 6816, 6406, 6407, 6285, 6284]
def inverse12 : Nat → Nat := invAt [(1,1),(394,14937),(395,12663),(556,1271),(557,1794),(934,1965),(935,12116)]
theorem witness12 : 6 ≤ diffUnif 14 14858 := by
  have h : (points12).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 14858 1789 points12 inverse12
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness12

def points13 : List Nat := [1151, 1150, 10352, 10353, 3075, 3074]
def inverse13 : Nat → Nat := invAt [(1,1),(2172,3994),(2173,706),(9330,12303),(9331,6752),(11278,5884),(11279,13659)]
theorem witness13 : 6 ≤ diffUnif 14 14731 := by
  have h : (points13).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 14731 1941 points13 inverse13
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness13

def points14 : List Nat := [1674, 1675, 3636, 3637, 14236, 14237]
def inverse14 : Nat → Nat := invAt [(1,1),(2238,803),(2239,1891),(12566,6013),(12567,13819),(14760,3991),(14761,2848)]
theorem witness14 : 6 ≤ diffUnif 14 6349 := by
  have h : (points14).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 6349 2073 points14 inverse14
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness14

def points15 : List Nat := [2450, 2451, 11965, 11964, 9850, 9851]
def inverse15 : Nat → Nat := invAt [(1,1),(2246,10342),(2247,3376),(10030,12945),(10031,8986),(12264,14018),(12265,2963)]
theorem witness15 : 6 ≤ diffUnif 14 14350 := by
  have h : (points15).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 14350 4289 points15 inverse15
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness15

def points16 : List Nat := [14890, 14891, 2286, 2287, 1468, 1469]
def inverse16 : Nat → Nat := invAt [(1,1),(3410,8774),(3411,12143),(12996,6342),(12997,4982),(16278,7777),(16279,4856)]
theorem witness16 : 6 ≤ diffUnif 14 6095 := by
  have h : (points16).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 6095 12883 points16 inverse16
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness16

def points17 : List Nat := [13244, 13245, 8870, 8871, 12257, 12256]
def inverse17 : Nat → Nat := invAt [(1,1),(3398,13684),(3399,5132),(4378,1323),(4379,14290),(7260,3052),(7261,4830)]
theorem witness17 : 6 ≤ diffUnif 14 5968 := by
  have h : (points17).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 5968 9754 points17 inverse17
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness17

def points18 : List Nat := [14512, 14513, 8202, 8203, 998, 999]
def inverse18 : Nat → Nat := invAt [(1,1),(6330,2107),(6331,13457),(9196,2103),(9197,13824),(15190,204),(15191,15113)]
theorem witness18 : 6 ≤ diffUnif 14 14096 := by
  have h : (points18).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 14096 6541 points18 inverse18
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness18

def points19 : List Nat := [3260, 3261, 7055, 7054, 8678, 8679]
def inverse19 : Nat → Nat := invAt [(1,1),(5938,6999),(5939,12278),(11610,6673),(11611,3810),(14952,4089),(14953,13)]
theorem witness19 : 6 ≤ diffUnif 14 13969 := by
  have h : (points19).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 13969 16347 points19 inverse19
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness19

def points20 : List Nat := [1496, 1497, 941, 940, 4923, 4922]
def inverse20 : Nat → Nat := invAt [(1,1),(1652,941),(1653,15227),(4246,15631),(4247,1352),(5858,16137),(5859,8246)]
theorem witness20 : 6 ≤ diffUnif 14 5714 := by
  have h : (points20).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 5714 12499 points20 inverse20
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness20

def points21 : List Nat := [4923, 4922, 10462, 10463, 3985, 3984]
def inverse21 : Nat → Nat := invAt [(1,1),(7338,5534),(7339,11653),(10062,9453),(10063,4076),(15332,10442),(15333,11641)]
theorem witness21 : 6 ≤ diffUnif 14 13715 := by
  have h : (points21).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 13715 589 points21 inverse21
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness21

def points22 : List Nat := [1968, 1969, 4227, 4226, 10347, 10346]
def inverse22 : Nat → Nat := invAt [(1,1),(5938,6999),(5939,12278),(12250,1980),(12251,5969),(14568,5907),(14569,16323)]
theorem witness22 : 6 ≤ diffUnif 14 13334 := by
  have h : (points22).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 13334 11756 points22 inverse22
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness22

def points23 : List Nat := [16128, 16129, 2967, 2966, 581, 580]
def inverse23 : Nat → Nat := invAt [(1,1),(2514,3430),(2515,3472),(13462,8568),(13463,16243),(15684,11294),(15685,7596)]
theorem witness23 : 6 ≤ diffUnif 14 13207 := by
  have h : (points23).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 13207 1810 points23 inverse23
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness23

def points24 : List Nat := [0, 1, 5939, 5938, 4825, 4824]
def inverse24 : Nat → Nat := invAt [(1,1),(1514,13336),(1515,2546),(4824,8073),(4825,5755),(5938,6999),(5939,12278)]
theorem witness24 : 6 ≤ diffUnif 14 4952 := by
  have h : (points24).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 4952 1 points24 inverse24
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness24

def points25 : List Nat := [6780, 6781, 9497, 9496, 15289, 15288]
def inverse25 : Nat → Nat := invAt [(1,1),(7840,1672),(7841,14212),(8644,13576),(8645,11628),(16228,6096),(16229,9939)]
theorem witness25 : 6 ≤ diffUnif 14 4825 := by
  have h : (points25).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 4825 5033 points25 inverse25
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness25

def points26 : List Nat := [15706, 15707, 2136, 2137, 4300, 4301]
def inverse26 : Nat → Nat := invAt [(1,1),(6292,1733),(6293,14379),(11670,3611),(11671,10358),(13570,10131),(13571,6646)]
theorem witness26 : 6 ≤ diffUnif 14 12953 := by
  have h : (points26).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 12953 1006 points26 inverse26
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness26

def points27 : List Nat := [9993, 9992, 1465, 1464, 4542, 4543]
def inverse27 : Nat → Nat := invAt [(1,1),(5126,2205),(5127,4997),(8880,11964),(8881,3902),(14006,7770),(14007,4754)]
theorem witness27 : 6 ≤ diffUnif 14 12826 := by
  have h : (points27).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 12826 12448 points27 inverse27
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness27

def points28 : List Nat := [1514, 1515, 9600, 9601, 6311, 6310]
def inverse28 : Nat → Nat := invAt [(1,1),(7500,6016),(7501,910),(8298,8902),(8299,3579),(15654,7578),(15655,7977)]
theorem witness28 : 6 ≤ diffUnif 14 4571 := by
  have h : (points28).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 4571 5897 points28 inverse28
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness28

def points29 : List Nat := [12978, 12979, 2834, 2835, 9086, 9087]
def inverse29 : Nat → Nat := invAt [(1,1),(4556,7586),(4557,3530),(10348,9554),(10349,12016),(14752,10658),(14753,5302)]
theorem witness29 : 6 ≤ diffUnif 14 4444 := by
  have h : (points29).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 4444 15445 points29 inverse29
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness29

def points30 : List Nat := [6168, 6169, 1732, 1733, 9850, 9851]
def inverse30 : Nat → Nat := invAt [(1,1),(7900,11700),(7901,11518),(8382,7333),(8383,330),(15970,11581),(15971,15869)]
theorem witness30 : 6 ≤ diffUnif 14 12572 := by
  have h : (points30).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 12572 14503 points30 inverse30
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness30

def points31 : List Nat := [10360, 10361, 8937, 8936, 3612, 3613]
def inverse31 : Nat → Nat := invAt [(1,1),(2704,10331),(2705,10673),(9828,7561),(9829,8409),(11508,4036),(11509,15723)]
theorem witness31 : 6 ≤ diffUnif 14 12445 := by
  have h : (points31).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 12445 2247 points31 inverse31
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness31

def points32 : List Nat := [10788, 10789, 16168, 16169, 11673, 11672]
def inverse32 : Nat → Nat := invAt [(1,1),(1980,12250),(1981,5968),(4784,13491),(4785,3966),(5388,12799),(5389,9730)]
theorem witness32 : 6 ≤ diffUnif 14 4190 := by
  have h : (points32).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 4190 4491 points32 inverse32
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness32

def points33 : List Nat := [13198, 13199, 7277, 7276, 3318, 3319]
def inverse33 : Nat → Nat := invAt [(1,1),(4250,6649),(4251,5941),(12258,10308),(12259,10128),(16248,13430),(16249,8107)]
theorem witness33 : 6 ≤ diffUnif 14 4063 := by
  have h : (points33).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 4063 15938 points33 inverse33
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness33
end MathFleet.W104.CompositePeriodNext14

namespace MathFleet.W104.CompositePeriodNext68
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 68 513 2 69 (2^68) = 2 := by decide +kernel

def points0 : List Nat := [66265501827263443182, 66265501827263443183, 283954330622557193952, 283954330622557193953, 199825068074462114308, 199825068074462114309]
def inverse0 : Nat → Nat := invAt [(1,1),(105026528875555386596,121228868061065105782),(105026528875555386597,136455501628291690137),(170830288605253550826,171911950293596132594),(170830288605253550827,23572889104272797137),(238886183178012309006,61205101819340452219),(238886183178012309007,144688276753300360102)]
theorem witness0 : 6 ≤ diffUnif 68 2027224563593 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 68 513 68 2027224563593 7404155787761077794 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.CompositePeriodNext68

namespace MathFleet.W104.CompositePeriodNext148
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 148 134217729 2 149 (2^148) = 2 := by decide +kernel

def points0 : List Nat := [70198190813894938859228007881143353459643954, 70198190813894938859228007881143353459643955, 67403535829367241892654324734297224408722136, 67403535829367241892654324734297224408722137, 330995935669589186226091437614165648907085157, 330995935669589186226091437614165648907085156]
def inverse0 : Nat → Nat := invAt [(1,1),(2794655982770868526949771519883261939252458,350803107754381169445729407469187778051296713),(2794655982770868526949771519883261939252459,203480668540499106737458388797232777037564201),(308237489912486230001891634457215526180573116,123510463247133327749453692598559729600471797),(308237489912486230001891634457215526180573117,287447825172874681261129380981855495137017638),(311029079407585125458565110784586823202648918,346289606456619622570088423490800841624778458),(311029079407585125458565110784586823202648919,126966472275244433362131911093632542007038707)]
theorem witness0 : 6 ≤ diffUnif 148 982252228436886204448715 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 148 134217729 148 982252228436886204448715 251391932101699141230277561812360735054481898 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.CompositePeriodNext148
