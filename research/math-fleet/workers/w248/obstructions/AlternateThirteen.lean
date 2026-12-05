import Init

namespace CayleyGrowth.AlternateThirteen

structure M where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving BEq, DecidableEq

def one : M := ⟨1,0,0,1⟩
def S : M := ⟨0,12,1,0⟩
def T : M := ⟨6,10,9,0⟩
def mul (x y : M) : M :=
  ⟨(x.a*y.a+x.b*y.c)%13,(x.a*y.b+x.b*y.d)%13,
   (x.c*y.a+x.d*y.c)%13,(x.c*y.b+x.d*y.d)%13⟩
def inv (x : M) : M := ⟨x.d,(13-x.b)%13,(13-x.c)%13,x.a⟩
def words : List M := [S,inv S,T,inv T]
def unitDet (x : M) : Bool := ((x.a*x.d + 13 - (x.b*x.c)%13)%13) == 1

def fieldInverse : Array Nat := #[0,1,7,9,10,8,11,2,5,3,4,6,12]
def rank (x : M) : Nat :=
  if x.a == 0 then (x.b-1)*13 + x.d else 156 + (x.a-1)*169 + x.b*13 + x.c

def chart (i : Nat) : M :=
  if i < 156 then
    let b := i / 13 + 1
    ⟨0,b,13-fieldInverse[b]!,i%13⟩
  else
    let j := i-156
    let a := j/169+1
    let b := (j%169)/13
    let c := j%13
    ⟨a,b,c,((1+b*c)*fieldInverse[a]!)%13⟩

def packed : Nat := 0x4356a638ed73e2b5360f6b5ec2220b3c131541ec72d266394c6ba097a9f139d4b72daa41dad5aa0b8b1ce69d10711af6b8ec7a1b07c1ac335cd12e2c639ee7a5116216f691ce63d6c5be053b18a7be0b6aa2b6260f221ab5c20a4b14b6b4ce6ba2a5c54b7b9cf5aa2b1452a63548645f08150a4c5ae7a1ca4b5ec3c1ed715e773dcc6460e3b56e8ad6382d6d3b60a61a0a8c18e835e88b18e61ce878dac8bda96ba0d62a2f6ad6e72d2f2c5c77918b839a973dec7260d63566431ce4b5686410b4418f8b1838a61172988715ed740ed3bded7396e8b22a599ce32dd06a5ac7bcab62d4c89d497b12c729ee5b5e8641447456e53dec7b9d06a0cf7958c7358e845c84c1a25c5246c94d5c1b0494ea7a98d831ae5c18b73c8a6316c7b9506216d4b9ec821683adee8c18e6a08d8254e519b06bd2d5be0c6b5425c1297be2d8358f625ab1a98e828ad5b9507b5a7634ac541ae6adcc4ad8d4b20c4352b43ded6c1cd82d4e5096c6416b7c6115358811d4f526086b1ef825b07bd51590f062a0d7b12e428f072dca2bdcb631f072dc9429ea311cf635d0841464c168825cb839f0635aa12e094bdf15a5ae7c0ef1b9908216e630d05be096b5ae33dad7256563a2c646095add1722236b1aa6396a7a566840cb4c20a631f169cf06358b51d2f7b22f625c851e0e5b94d1bd6f6b16e52e0c6c206725ef6ae05635a96196f8b9e5831d063a286b12a7316783e25795eb73da97b60e799cb7c52c796047b18c52d2c839ec8c54b53a0b43cac7314a82cef4ad0f82189741ab52e2c3418e625a85aa2f634eb5312a545cd719ad7ae1152e06645ae2bcec4b62d640706bd2c52def644715b5cd83d0b7216f5b4ef6c071435ac6352e715ed740ed3bded739c96b18d6a224835c76adeb439687c1af6ae218b1ef5a98973603831b16a5877bdcd8b0d05aa305bcad339ae8a9496296d6b1f152d0d4b1cc399915a96d8392c441e85a5e75c14a63a057a1707296a8c58c741895a98c63c907bd898bd6e33dd0695cd7bced3c1cd795cb639496351173207640af745eb3312d730b05b5ef4b8d0835905a9cb635eb78daa72dd03a90e4b1ed63de93a96c6b2078b62f631508256681ccb4bd4b7314d6361143a2e5ad308b183730ab4b9ad799cd8b5307ae06631cb4360c70de783dcd4ae096bdcb795e58be0f7416e4c10b824ca7c20e6b1ee2194f5412e5ba0f6316e7950e5ba07521c963daa5320722e2a7be0d841ef635104a9ea3a50c6aa308bd6b8304b229ca5c1ae835ac7a1696a190625ac7a58e5b5cd829856aced6be0a72da55418c5116d4b1ec6c1ae7bd2982c4a6b5908ada97b60d329ca4bda4435cc845cf59e0b4418f725ab4320873d8b631447b96c52dcd641ac53d472c20d82daa934898ad2d8250e8c1cc6b9822bde64360e73d8f629cb8b88a8310f6bdcf5398963d2a3c56a5b1657bd8d4b60c599ce32d51645cb73de94c162535ac8450c53a304c46c645cc821688310b6a5cf620cb6b1b04b98f7392d7416c23cee8bde95b9cb5b5f1530b07352d7c58d1bd0d3b1cc6450f6c1cc3c5503315069dab5c06b5c5cb69dd08b20e7b8ef2b9af81d8c6a54e43dcd8a5487c20f8b10a6b149895cd7bced3c1cd795d1735c66b56a6254a82d6d411f04b171835707bd4c61cb07a98b7b1ce235eb431684bdcf73191591b16998d83e0d43d87735ed23a083b5ce6397052dad3a14d5ba2a39e2f53d307358b730c95b98f82a2951d704118f6b5f06c1717b9a77314b6a14b8a96f739eb545605452a835f062e0b0920c7c50c339ee7bdeb6396353d497c24f6b1cb1aa29441d17ba0481a0c6b9a8799cd7bcce341ce735ce740ce33ded719a86b9ac81a04839ef741098a86b731af8c1e953d415b98b7c9ee7b8cc445ec811eb82d907b60a4c541

def height (i : Nat) : Nat := (packed >>> (5*i))%32

def labels : Array Nat := ((List.range 2184).map height).toArray

def checkState (i : Nat) : Bool := Id.run do
  let x := chart i
  let h := height i
  if rank x != i || !unitDet x || ((h == 0) != (x == one)) then return false
  let mut predecessor := h == 0
  for a in words do
    let y := mul x a
    let j := rank y
    if j >= 2184 || chart j != y || !unitDet y then return false
    if height j > h+1 || mul y (inv a) != x then return false
    predecessor := predecessor || (height j + 1 == h)
  return predecessor

def checkChart (i : Nat) : Bool :=
  let x : M := ⟨i/2197,(i/169)%13,(i/13)%13,i%13⟩
  !unitDet x || ((rank x < 2184) && (chart (rank x) == x))

def sphere (d : Nat) : Nat :=
  (List.range 2184).countP (fun i => height i == d)

def chartBlock (k : Nat) : Bool := (List.range 169).all (fun j => checkChart (169*k+j))

private theorem chart_0 : chartBlock 0 = true := by decide +kernel
private theorem chart_1 : chartBlock 1 = true := by decide +kernel
private theorem chart_2 : chartBlock 2 = true := by decide +kernel
private theorem chart_3 : chartBlock 3 = true := by decide +kernel
private theorem chart_4 : chartBlock 4 = true := by decide +kernel
private theorem chart_5 : chartBlock 5 = true := by decide +kernel
private theorem chart_6 : chartBlock 6 = true := by decide +kernel
private theorem chart_7 : chartBlock 7 = true := by decide +kernel
private theorem chart_8 : chartBlock 8 = true := by decide +kernel
private theorem chart_9 : chartBlock 9 = true := by decide +kernel
private theorem chart_10 : chartBlock 10 = true := by decide +kernel
private theorem chart_11 : chartBlock 11 = true := by decide +kernel
private theorem chart_12 : chartBlock 12 = true := by decide +kernel
private theorem chart_13 : chartBlock 13 = true := by decide +kernel
private theorem chart_14 : chartBlock 14 = true := by decide +kernel
private theorem chart_15 : chartBlock 15 = true := by decide +kernel
private theorem chart_16 : chartBlock 16 = true := by decide +kernel
private theorem chart_17 : chartBlock 17 = true := by decide +kernel
private theorem chart_18 : chartBlock 18 = true := by decide +kernel
private theorem chart_19 : chartBlock 19 = true := by decide +kernel
private theorem chart_20 : chartBlock 20 = true := by decide +kernel
private theorem chart_21 : chartBlock 21 = true := by decide +kernel
private theorem chart_22 : chartBlock 22 = true := by decide +kernel
private theorem chart_23 : chartBlock 23 = true := by decide +kernel
private theorem chart_24 : chartBlock 24 = true := by decide +kernel
private theorem chart_25 : chartBlock 25 = true := by decide +kernel
private theorem chart_26 : chartBlock 26 = true := by decide +kernel
private theorem chart_27 : chartBlock 27 = true := by decide +kernel
private theorem chart_28 : chartBlock 28 = true := by decide +kernel
private theorem chart_29 : chartBlock 29 = true := by decide +kernel
private theorem chart_30 : chartBlock 30 = true := by decide +kernel
private theorem chart_31 : chartBlock 31 = true := by decide +kernel
private theorem chart_32 : chartBlock 32 = true := by decide +kernel
private theorem chart_33 : chartBlock 33 = true := by decide +kernel
private theorem chart_34 : chartBlock 34 = true := by decide +kernel
private theorem chart_35 : chartBlock 35 = true := by decide +kernel
private theorem chart_36 : chartBlock 36 = true := by decide +kernel
private theorem chart_37 : chartBlock 37 = true := by decide +kernel
private theorem chart_38 : chartBlock 38 = true := by decide +kernel
private theorem chart_39 : chartBlock 39 = true := by decide +kernel
private theorem chart_40 : chartBlock 40 = true := by decide +kernel
private theorem chart_41 : chartBlock 41 = true := by decide +kernel
private theorem chart_42 : chartBlock 42 = true := by decide +kernel
private theorem chart_43 : chartBlock 43 = true := by decide +kernel
private theorem chart_44 : chartBlock 44 = true := by decide +kernel
private theorem chart_45 : chartBlock 45 = true := by decide +kernel
private theorem chart_46 : chartBlock 46 = true := by decide +kernel
private theorem chart_47 : chartBlock 47 = true := by decide +kernel
private theorem chart_48 : chartBlock 48 = true := by decide +kernel
private theorem chart_49 : chartBlock 49 = true := by decide +kernel
private theorem chart_50 : chartBlock 50 = true := by decide +kernel
private theorem chart_51 : chartBlock 51 = true := by decide +kernel
private theorem chart_52 : chartBlock 52 = true := by decide +kernel
private theorem chart_53 : chartBlock 53 = true := by decide +kernel
private theorem chart_54 : chartBlock 54 = true := by decide +kernel
private theorem chart_55 : chartBlock 55 = true := by decide +kernel
private theorem chart_56 : chartBlock 56 = true := by decide +kernel
private theorem chart_57 : chartBlock 57 = true := by decide +kernel
private theorem chart_58 : chartBlock 58 = true := by decide +kernel
private theorem chart_59 : chartBlock 59 = true := by decide +kernel
private theorem chart_60 : chartBlock 60 = true := by decide +kernel
private theorem chart_61 : chartBlock 61 = true := by decide +kernel
private theorem chart_62 : chartBlock 62 = true := by decide +kernel
private theorem chart_63 : chartBlock 63 = true := by decide +kernel
private theorem chart_64 : chartBlock 64 = true := by decide +kernel
private theorem chart_65 : chartBlock 65 = true := by decide +kernel
private theorem chart_66 : chartBlock 66 = true := by decide +kernel
private theorem chart_67 : chartBlock 67 = true := by decide +kernel
private theorem chart_68 : chartBlock 68 = true := by decide +kernel
private theorem chart_69 : chartBlock 69 = true := by decide +kernel
private theorem chart_70 : chartBlock 70 = true := by decide +kernel
private theorem chart_71 : chartBlock 71 = true := by decide +kernel
private theorem chart_72 : chartBlock 72 = true := by decide +kernel
private theorem chart_73 : chartBlock 73 = true := by decide +kernel
private theorem chart_74 : chartBlock 74 = true := by decide +kernel
private theorem chart_75 : chartBlock 75 = true := by decide +kernel
private theorem chart_76 : chartBlock 76 = true := by decide +kernel
private theorem chart_77 : chartBlock 77 = true := by decide +kernel
private theorem chart_78 : chartBlock 78 = true := by decide +kernel
private theorem chart_79 : chartBlock 79 = true := by decide +kernel
private theorem chart_80 : chartBlock 80 = true := by decide +kernel
private theorem chart_81 : chartBlock 81 = true := by decide +kernel
private theorem chart_82 : chartBlock 82 = true := by decide +kernel
private theorem chart_83 : chartBlock 83 = true := by decide +kernel
private theorem chart_84 : chartBlock 84 = true := by decide +kernel
private theorem chart_85 : chartBlock 85 = true := by decide +kernel
private theorem chart_86 : chartBlock 86 = true := by decide +kernel
private theorem chart_87 : chartBlock 87 = true := by decide +kernel
private theorem chart_88 : chartBlock 88 = true := by decide +kernel
private theorem chart_89 : chartBlock 89 = true := by decide +kernel
private theorem chart_90 : chartBlock 90 = true := by decide +kernel
private theorem chart_91 : chartBlock 91 = true := by decide +kernel
private theorem chart_92 : chartBlock 92 = true := by decide +kernel
private theorem chart_93 : chartBlock 93 = true := by decide +kernel
private theorem chart_94 : chartBlock 94 = true := by decide +kernel
private theorem chart_95 : chartBlock 95 = true := by decide +kernel
private theorem chart_96 : chartBlock 96 = true := by decide +kernel
private theorem chart_97 : chartBlock 97 = true := by decide +kernel
private theorem chart_98 : chartBlock 98 = true := by decide +kernel
private theorem chart_99 : chartBlock 99 = true := by decide +kernel
private theorem chart_100 : chartBlock 100 = true := by decide +kernel
private theorem chart_101 : chartBlock 101 = true := by decide +kernel
private theorem chart_102 : chartBlock 102 = true := by decide +kernel
private theorem chart_103 : chartBlock 103 = true := by decide +kernel
private theorem chart_104 : chartBlock 104 = true := by decide +kernel
private theorem chart_105 : chartBlock 105 = true := by decide +kernel
private theorem chart_106 : chartBlock 106 = true := by decide +kernel
private theorem chart_107 : chartBlock 107 = true := by decide +kernel
private theorem chart_108 : chartBlock 108 = true := by decide +kernel
private theorem chart_109 : chartBlock 109 = true := by decide +kernel
private theorem chart_110 : chartBlock 110 = true := by decide +kernel
private theorem chart_111 : chartBlock 111 = true := by decide +kernel
private theorem chart_112 : chartBlock 112 = true := by decide +kernel
private theorem chart_113 : chartBlock 113 = true := by decide +kernel
private theorem chart_114 : chartBlock 114 = true := by decide +kernel
private theorem chart_115 : chartBlock 115 = true := by decide +kernel
private theorem chart_116 : chartBlock 116 = true := by decide +kernel
private theorem chart_117 : chartBlock 117 = true := by decide +kernel
private theorem chart_118 : chartBlock 118 = true := by decide +kernel
private theorem chart_119 : chartBlock 119 = true := by decide +kernel
private theorem chart_120 : chartBlock 120 = true := by decide +kernel
private theorem chart_121 : chartBlock 121 = true := by decide +kernel
private theorem chart_122 : chartBlock 122 = true := by decide +kernel
private theorem chart_123 : chartBlock 123 = true := by decide +kernel
private theorem chart_124 : chartBlock 124 = true := by decide +kernel
private theorem chart_125 : chartBlock 125 = true := by decide +kernel
private theorem chart_126 : chartBlock 126 = true := by decide +kernel
private theorem chart_127 : chartBlock 127 = true := by decide +kernel
private theorem chart_128 : chartBlock 128 = true := by decide +kernel
private theorem chart_129 : chartBlock 129 = true := by decide +kernel
private theorem chart_130 : chartBlock 130 = true := by decide +kernel
private theorem chart_131 : chartBlock 131 = true := by decide +kernel
private theorem chart_132 : chartBlock 132 = true := by decide +kernel
private theorem chart_133 : chartBlock 133 = true := by decide +kernel
private theorem chart_134 : chartBlock 134 = true := by decide +kernel
private theorem chart_135 : chartBlock 135 = true := by decide +kernel
private theorem chart_136 : chartBlock 136 = true := by decide +kernel
private theorem chart_137 : chartBlock 137 = true := by decide +kernel
private theorem chart_138 : chartBlock 138 = true := by decide +kernel
private theorem chart_139 : chartBlock 139 = true := by decide +kernel
private theorem chart_140 : chartBlock 140 = true := by decide +kernel
private theorem chart_141 : chartBlock 141 = true := by decide +kernel
private theorem chart_142 : chartBlock 142 = true := by decide +kernel
private theorem chart_143 : chartBlock 143 = true := by decide +kernel
private theorem chart_144 : chartBlock 144 = true := by decide +kernel
private theorem chart_145 : chartBlock 145 = true := by decide +kernel
private theorem chart_146 : chartBlock 146 = true := by decide +kernel
private theorem chart_147 : chartBlock 147 = true := by decide +kernel
private theorem chart_148 : chartBlock 148 = true := by decide +kernel
private theorem chart_149 : chartBlock 149 = true := by decide +kernel
private theorem chart_150 : chartBlock 150 = true := by decide +kernel
private theorem chart_151 : chartBlock 151 = true := by decide +kernel
private theorem chart_152 : chartBlock 152 = true := by decide +kernel
private theorem chart_153 : chartBlock 153 = true := by decide +kernel
private theorem chart_154 : chartBlock 154 = true := by decide +kernel
private theorem chart_155 : chartBlock 155 = true := by decide +kernel
private theorem chart_156 : chartBlock 156 = true := by decide +kernel
private theorem chart_157 : chartBlock 157 = true := by decide +kernel
private theorem chart_158 : chartBlock 158 = true := by decide +kernel
private theorem chart_159 : chartBlock 159 = true := by decide +kernel
private theorem chart_160 : chartBlock 160 = true := by decide +kernel
private theorem chart_161 : chartBlock 161 = true := by decide +kernel
private theorem chart_162 : chartBlock 162 = true := by decide +kernel
private theorem chart_163 : chartBlock 163 = true := by decide +kernel
private theorem chart_164 : chartBlock 164 = true := by decide +kernel
private theorem chart_165 : chartBlock 165 = true := by decide +kernel
private theorem chart_166 : chartBlock 166 = true := by decide +kernel
private theorem chart_167 : chartBlock 167 = true := by decide +kernel
private theorem chart_168 : chartBlock 168 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem chart_all : (List.range 169).all chartBlock = true := by
  change (chartBlock 0 && (chartBlock 1 && (chartBlock 2 && (chartBlock 3 && (chartBlock 4 && (chartBlock 5 && (chartBlock 6 && (chartBlock 7 && (chartBlock 8 && (chartBlock 9 && (chartBlock 10 && (chartBlock 11 && (chartBlock 12 && (chartBlock 13 && (chartBlock 14 && (chartBlock 15 && (chartBlock 16 && (chartBlock 17 && (chartBlock 18 && (chartBlock 19 && (chartBlock 20 && (chartBlock 21 && (chartBlock 22 && (chartBlock 23 && (chartBlock 24 && (chartBlock 25 && (chartBlock 26 && (chartBlock 27 && (chartBlock 28 && (chartBlock 29 && (chartBlock 30 && (chartBlock 31 && (chartBlock 32 && (chartBlock 33 && (chartBlock 34 && (chartBlock 35 && (chartBlock 36 && (chartBlock 37 && (chartBlock 38 && (chartBlock 39 && (chartBlock 40 && (chartBlock 41 && (chartBlock 42 && (chartBlock 43 && (chartBlock 44 && (chartBlock 45 && (chartBlock 46 && (chartBlock 47 && (chartBlock 48 && (chartBlock 49 && (chartBlock 50 && (chartBlock 51 && (chartBlock 52 && (chartBlock 53 && (chartBlock 54 && (chartBlock 55 && (chartBlock 56 && (chartBlock 57 && (chartBlock 58 && (chartBlock 59 && (chartBlock 60 && (chartBlock 61 && (chartBlock 62 && (chartBlock 63 && (chartBlock 64 && (chartBlock 65 && (chartBlock 66 && (chartBlock 67 && (chartBlock 68 && (chartBlock 69 && (chartBlock 70 && (chartBlock 71 && (chartBlock 72 && (chartBlock 73 && (chartBlock 74 && (chartBlock 75 && (chartBlock 76 && (chartBlock 77 && (chartBlock 78 && (chartBlock 79 && (chartBlock 80 && (chartBlock 81 && (chartBlock 82 && (chartBlock 83 && (chartBlock 84 && (chartBlock 85 && (chartBlock 86 && (chartBlock 87 && (chartBlock 88 && (chartBlock 89 && (chartBlock 90 && (chartBlock 91 && (chartBlock 92 && (chartBlock 93 && (chartBlock 94 && (chartBlock 95 && (chartBlock 96 && (chartBlock 97 && (chartBlock 98 && (chartBlock 99 && (chartBlock 100 && (chartBlock 101 && (chartBlock 102 && (chartBlock 103 && (chartBlock 104 && (chartBlock 105 && (chartBlock 106 && (chartBlock 107 && (chartBlock 108 && (chartBlock 109 && (chartBlock 110 && (chartBlock 111 && (chartBlock 112 && (chartBlock 113 && (chartBlock 114 && (chartBlock 115 && (chartBlock 116 && (chartBlock 117 && (chartBlock 118 && (chartBlock 119 && (chartBlock 120 && (chartBlock 121 && (chartBlock 122 && (chartBlock 123 && (chartBlock 124 && (chartBlock 125 && (chartBlock 126 && (chartBlock 127 && (chartBlock 128 && (chartBlock 129 && (chartBlock 130 && (chartBlock 131 && (chartBlock 132 && (chartBlock 133 && (chartBlock 134 && (chartBlock 135 && (chartBlock 136 && (chartBlock 137 && (chartBlock 138 && (chartBlock 139 && (chartBlock 140 && (chartBlock 141 && (chartBlock 142 && (chartBlock 143 && (chartBlock 144 && (chartBlock 145 && (chartBlock 146 && (chartBlock 147 && (chartBlock 148 && (chartBlock 149 && (chartBlock 150 && (chartBlock 151 && (chartBlock 152 && (chartBlock 153 && (chartBlock 154 && (chartBlock 155 && (chartBlock 156 && (chartBlock 157 && (chartBlock 158 && (chartBlock 159 && (chartBlock 160 && (chartBlock 161 && (chartBlock 162 && (chartBlock 163 && (chartBlock 164 && (chartBlock 165 && (chartBlock 166 && (chartBlock 167 && (chartBlock 168 && true))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = true
  simp only [chart_0, chart_1, chart_2, chart_3, chart_4, chart_5, chart_6, chart_7, chart_8, chart_9, chart_10, chart_11, chart_12, chart_13, chart_14, chart_15, chart_16, chart_17, chart_18, chart_19, chart_20, chart_21, chart_22, chart_23, chart_24, chart_25, chart_26, chart_27, chart_28, chart_29, chart_30, chart_31, chart_32, chart_33, chart_34, chart_35, chart_36, chart_37, chart_38, chart_39, chart_40, chart_41, chart_42, chart_43, chart_44, chart_45, chart_46, chart_47, chart_48, chart_49, chart_50, chart_51, chart_52, chart_53, chart_54, chart_55, chart_56, chart_57, chart_58, chart_59, chart_60, chart_61, chart_62, chart_63, chart_64, chart_65, chart_66, chart_67, chart_68, chart_69, chart_70, chart_71, chart_72, chart_73, chart_74, chart_75, chart_76, chart_77, chart_78, chart_79, chart_80, chart_81, chart_82, chart_83, chart_84, chart_85, chart_86, chart_87, chart_88, chart_89, chart_90, chart_91, chart_92, chart_93, chart_94, chart_95, chart_96, chart_97, chart_98, chart_99, chart_100, chart_101, chart_102, chart_103, chart_104, chart_105, chart_106, chart_107, chart_108, chart_109, chart_110, chart_111, chart_112, chart_113, chart_114, chart_115, chart_116, chart_117, chart_118, chart_119, chart_120, chart_121, chart_122, chart_123, chart_124, chart_125, chart_126, chart_127, chart_128, chart_129, chart_130, chart_131, chart_132, chart_133, chart_134, chart_135, chart_136, chart_137, chart_138, chart_139, chart_140, chart_141, chart_142, chart_143, chart_144, chart_145, chart_146, chart_147, chart_148, chart_149, chart_150, chart_151, chart_152, chart_153, chart_154, chart_155, chart_156, chart_157, chart_158, chart_159, chart_160, chart_161, chart_162, chart_163, chart_164, chart_165, chart_166, chart_167, chart_168, Bool.true_and]

private theorem chart_valid (i : Nat) (hi : i < 28561) : checkChart i = true := by
  have hk : i/169 < 169 := by omega
  have hj : i%169 < 169 := Nat.mod_lt _ (by decide)
  have hh := List.all_eq_true.mp chart_all (i/169) (List.mem_range.mpr hk)
  unfold chartBlock at hh
  have hs := List.all_eq_true.mp hh (i%169) (List.mem_range.mpr hj)
  have he : 169*(i/169) + i%169 = i := by omega
  simpa only [he] using hs
def stateBlock (k : Nat) : Bool := (List.range 21).all (fun j => checkState (21*k+j))

private theorem state_0 : stateBlock 0 = true := by decide +kernel
private theorem state_1 : stateBlock 1 = true := by decide +kernel
private theorem state_2 : stateBlock 2 = true := by decide +kernel
private theorem state_3 : stateBlock 3 = true := by decide +kernel
private theorem state_4 : stateBlock 4 = true := by decide +kernel
private theorem state_5 : stateBlock 5 = true := by decide +kernel
private theorem state_6 : stateBlock 6 = true := by decide +kernel
private theorem state_7 : stateBlock 7 = true := by decide +kernel
private theorem state_8 : stateBlock 8 = true := by decide +kernel
private theorem state_9 : stateBlock 9 = true := by decide +kernel
private theorem state_10 : stateBlock 10 = true := by decide +kernel
private theorem state_11 : stateBlock 11 = true := by decide +kernel
private theorem state_12 : stateBlock 12 = true := by decide +kernel
private theorem state_13 : stateBlock 13 = true := by decide +kernel
private theorem state_14 : stateBlock 14 = true := by decide +kernel
private theorem state_15 : stateBlock 15 = true := by decide +kernel
private theorem state_16 : stateBlock 16 = true := by decide +kernel
private theorem state_17 : stateBlock 17 = true := by decide +kernel
private theorem state_18 : stateBlock 18 = true := by decide +kernel
private theorem state_19 : stateBlock 19 = true := by decide +kernel
private theorem state_20 : stateBlock 20 = true := by decide +kernel
private theorem state_21 : stateBlock 21 = true := by decide +kernel
private theorem state_22 : stateBlock 22 = true := by decide +kernel
private theorem state_23 : stateBlock 23 = true := by decide +kernel
private theorem state_24 : stateBlock 24 = true := by decide +kernel
private theorem state_25 : stateBlock 25 = true := by decide +kernel
private theorem state_26 : stateBlock 26 = true := by decide +kernel
private theorem state_27 : stateBlock 27 = true := by decide +kernel
private theorem state_28 : stateBlock 28 = true := by decide +kernel
private theorem state_29 : stateBlock 29 = true := by decide +kernel
private theorem state_30 : stateBlock 30 = true := by decide +kernel
private theorem state_31 : stateBlock 31 = true := by decide +kernel
private theorem state_32 : stateBlock 32 = true := by decide +kernel
private theorem state_33 : stateBlock 33 = true := by decide +kernel
private theorem state_34 : stateBlock 34 = true := by decide +kernel
private theorem state_35 : stateBlock 35 = true := by decide +kernel
private theorem state_36 : stateBlock 36 = true := by decide +kernel
private theorem state_37 : stateBlock 37 = true := by decide +kernel
private theorem state_38 : stateBlock 38 = true := by decide +kernel
private theorem state_39 : stateBlock 39 = true := by decide +kernel
private theorem state_40 : stateBlock 40 = true := by decide +kernel
private theorem state_41 : stateBlock 41 = true := by decide +kernel
private theorem state_42 : stateBlock 42 = true := by decide +kernel
private theorem state_43 : stateBlock 43 = true := by decide +kernel
private theorem state_44 : stateBlock 44 = true := by decide +kernel
private theorem state_45 : stateBlock 45 = true := by decide +kernel
private theorem state_46 : stateBlock 46 = true := by decide +kernel
private theorem state_47 : stateBlock 47 = true := by decide +kernel
private theorem state_48 : stateBlock 48 = true := by decide +kernel
private theorem state_49 : stateBlock 49 = true := by decide +kernel
private theorem state_50 : stateBlock 50 = true := by decide +kernel
private theorem state_51 : stateBlock 51 = true := by decide +kernel
private theorem state_52 : stateBlock 52 = true := by decide +kernel
private theorem state_53 : stateBlock 53 = true := by decide +kernel
private theorem state_54 : stateBlock 54 = true := by decide +kernel
private theorem state_55 : stateBlock 55 = true := by decide +kernel
private theorem state_56 : stateBlock 56 = true := by decide +kernel
private theorem state_57 : stateBlock 57 = true := by decide +kernel
private theorem state_58 : stateBlock 58 = true := by decide +kernel
private theorem state_59 : stateBlock 59 = true := by decide +kernel
private theorem state_60 : stateBlock 60 = true := by decide +kernel
private theorem state_61 : stateBlock 61 = true := by decide +kernel
private theorem state_62 : stateBlock 62 = true := by decide +kernel
private theorem state_63 : stateBlock 63 = true := by decide +kernel
private theorem state_64 : stateBlock 64 = true := by decide +kernel
private theorem state_65 : stateBlock 65 = true := by decide +kernel
private theorem state_66 : stateBlock 66 = true := by decide +kernel
private theorem state_67 : stateBlock 67 = true := by decide +kernel
private theorem state_68 : stateBlock 68 = true := by decide +kernel
private theorem state_69 : stateBlock 69 = true := by decide +kernel
private theorem state_70 : stateBlock 70 = true := by decide +kernel
private theorem state_71 : stateBlock 71 = true := by decide +kernel
private theorem state_72 : stateBlock 72 = true := by decide +kernel
private theorem state_73 : stateBlock 73 = true := by decide +kernel
private theorem state_74 : stateBlock 74 = true := by decide +kernel
private theorem state_75 : stateBlock 75 = true := by decide +kernel
private theorem state_76 : stateBlock 76 = true := by decide +kernel
private theorem state_77 : stateBlock 77 = true := by decide +kernel
private theorem state_78 : stateBlock 78 = true := by decide +kernel
private theorem state_79 : stateBlock 79 = true := by decide +kernel
private theorem state_80 : stateBlock 80 = true := by decide +kernel
private theorem state_81 : stateBlock 81 = true := by decide +kernel
private theorem state_82 : stateBlock 82 = true := by decide +kernel
private theorem state_83 : stateBlock 83 = true := by decide +kernel
private theorem state_84 : stateBlock 84 = true := by decide +kernel
private theorem state_85 : stateBlock 85 = true := by decide +kernel
private theorem state_86 : stateBlock 86 = true := by decide +kernel
private theorem state_87 : stateBlock 87 = true := by decide +kernel
private theorem state_88 : stateBlock 88 = true := by decide +kernel
private theorem state_89 : stateBlock 89 = true := by decide +kernel
private theorem state_90 : stateBlock 90 = true := by decide +kernel
private theorem state_91 : stateBlock 91 = true := by decide +kernel
private theorem state_92 : stateBlock 92 = true := by decide +kernel
private theorem state_93 : stateBlock 93 = true := by decide +kernel
private theorem state_94 : stateBlock 94 = true := by decide +kernel
private theorem state_95 : stateBlock 95 = true := by decide +kernel
private theorem state_96 : stateBlock 96 = true := by decide +kernel
private theorem state_97 : stateBlock 97 = true := by decide +kernel
private theorem state_98 : stateBlock 98 = true := by decide +kernel
private theorem state_99 : stateBlock 99 = true := by decide +kernel
private theorem state_100 : stateBlock 100 = true := by decide +kernel
private theorem state_101 : stateBlock 101 = true := by decide +kernel
private theorem state_102 : stateBlock 102 = true := by decide +kernel
private theorem state_103 : stateBlock 103 = true := by decide +kernel

private theorem state_all : (List.range 104).all stateBlock = true := by
  change (stateBlock 0 && (stateBlock 1 && (stateBlock 2 && (stateBlock 3 && (stateBlock 4 && (stateBlock 5 && (stateBlock 6 && (stateBlock 7 && (stateBlock 8 && (stateBlock 9 && (stateBlock 10 && (stateBlock 11 && (stateBlock 12 && (stateBlock 13 && (stateBlock 14 && (stateBlock 15 && (stateBlock 16 && (stateBlock 17 && (stateBlock 18 && (stateBlock 19 && (stateBlock 20 && (stateBlock 21 && (stateBlock 22 && (stateBlock 23 && (stateBlock 24 && (stateBlock 25 && (stateBlock 26 && (stateBlock 27 && (stateBlock 28 && (stateBlock 29 && (stateBlock 30 && (stateBlock 31 && (stateBlock 32 && (stateBlock 33 && (stateBlock 34 && (stateBlock 35 && (stateBlock 36 && (stateBlock 37 && (stateBlock 38 && (stateBlock 39 && (stateBlock 40 && (stateBlock 41 && (stateBlock 42 && (stateBlock 43 && (stateBlock 44 && (stateBlock 45 && (stateBlock 46 && (stateBlock 47 && (stateBlock 48 && (stateBlock 49 && (stateBlock 50 && (stateBlock 51 && (stateBlock 52 && (stateBlock 53 && (stateBlock 54 && (stateBlock 55 && (stateBlock 56 && (stateBlock 57 && (stateBlock 58 && (stateBlock 59 && (stateBlock 60 && (stateBlock 61 && (stateBlock 62 && (stateBlock 63 && (stateBlock 64 && (stateBlock 65 && (stateBlock 66 && (stateBlock 67 && (stateBlock 68 && (stateBlock 69 && (stateBlock 70 && (stateBlock 71 && (stateBlock 72 && (stateBlock 73 && (stateBlock 74 && (stateBlock 75 && (stateBlock 76 && (stateBlock 77 && (stateBlock 78 && (stateBlock 79 && (stateBlock 80 && (stateBlock 81 && (stateBlock 82 && (stateBlock 83 && (stateBlock 84 && (stateBlock 85 && (stateBlock 86 && (stateBlock 87 && (stateBlock 88 && (stateBlock 89 && (stateBlock 90 && (stateBlock 91 && (stateBlock 92 && (stateBlock 93 && (stateBlock 94 && (stateBlock 95 && (stateBlock 96 && (stateBlock 97 && (stateBlock 98 && (stateBlock 99 && (stateBlock 100 && (stateBlock 101 && (stateBlock 102 && (stateBlock 103 && true)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = true
  simp only [state_0, state_1, state_2, state_3, state_4, state_5, state_6, state_7, state_8, state_9, state_10, state_11, state_12, state_13, state_14, state_15, state_16, state_17, state_18, state_19, state_20, state_21, state_22, state_23, state_24, state_25, state_26, state_27, state_28, state_29, state_30, state_31, state_32, state_33, state_34, state_35, state_36, state_37, state_38, state_39, state_40, state_41, state_42, state_43, state_44, state_45, state_46, state_47, state_48, state_49, state_50, state_51, state_52, state_53, state_54, state_55, state_56, state_57, state_58, state_59, state_60, state_61, state_62, state_63, state_64, state_65, state_66, state_67, state_68, state_69, state_70, state_71, state_72, state_73, state_74, state_75, state_76, state_77, state_78, state_79, state_80, state_81, state_82, state_83, state_84, state_85, state_86, state_87, state_88, state_89, state_90, state_91, state_92, state_93, state_94, state_95, state_96, state_97, state_98, state_99, state_100, state_101, state_102, state_103, Bool.true_and]

private theorem state_valid (i : Nat) (hi : i < 2184) : checkState i = true := by
  have hk : i/21 < 104 := by omega
  have hj : i%21 < 21 := Nat.mod_lt _ (by decide)
  have hh := List.all_eq_true.mp state_all (i/21) (List.mem_range.mpr hk)
  unfold stateBlock at hh
  have hs := List.all_eq_true.mp hh (i%21) (List.mem_range.mpr hj)
  have he : 21*(i/21) + i%21 = i := by omega
  simpa only [he] using hs

theorem complete_chart : ((List.range 28561).all checkChart) = true :=
  List.all_eq_true.mpr fun i hi => chart_valid i (List.mem_range.mp hi)

theorem exact_distance_certificate :
    labels.size = 2184 ∧ ((List.range 2184).all checkState) = true := by
  constructor
  · simp [labels]
  · exact List.all_eq_true.mpr fun i hi => state_valid i (List.mem_range.mp hi)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem certified_middle_valley : sphere 13 = 254 ∧ sphere 14 = 252 ∧ sphere 15 = 254 := by
  decide +kernel

theorem modular_relations :
    mul S S = (⟨12,0,0,12⟩ : M) ∧
    mul (mul (mul S T) (mul S T)) (mul S T) = mul S S := by decide

end CayleyGrowth.AlternateThirteen

#print axioms CayleyGrowth.AlternateThirteen.complete_chart
#print axioms CayleyGrowth.AlternateThirteen.exact_distance_certificate
#print axioms CayleyGrowth.AlternateThirteen.certified_middle_valley
#print axioms CayleyGrowth.AlternateThirteen.modular_relations
