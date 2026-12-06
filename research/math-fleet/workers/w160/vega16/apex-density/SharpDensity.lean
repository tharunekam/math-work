import W160Mask

/-! Exact ordered density of the Vega16 in @AmfixXx’s reduction of @sanchan’s case. The certificate uses two complementary linear cases. -/
namespace W160SharpDensity

open W160VegaRounding
open scoped BigOperators

private def index : V → Nat
  | .inl i => i.val
  | .inr i => 8+i.val

private def masks : Array Nat := #[2360,2416,2528,4615,4739,4801,9223,9230,9244,9272,17027,17089,18544,18656,19136,24590,24604,25095,26680,27136,33136,33248,33806,33820,34104,36995,37057,37312,37895,38144]
private def lowRows : Array (Array Int) := #[
  #[-164,-89,196,196,-89,-164,166,166,-44,-44,61,-44,-44,61,-89,-89],
  #[-179,-179,136,136,-179,-179,136,136,-29,-29,91,-29,-29,91,31,31],
  #[0,0,0,0,0,0,0,0,1,-1,-1,-1,1,1,1,-1],
  #[0,0,0,0,0,0,0,0,-1,1,1,1,-1,-1,-1,1],
  #[1,-44,-14,-14,-44,1,-59,-59,1,1,31,1,1,31,76,76],
  #[-1,-16,14,14,-16,-1,-16,-16,-1,-1,14,-1,-1,14,14,14],
  #[-59,-14,-44,-44,-14,-59,61,61,1,1,1,1,1,1,16,16],
  #[0,0,0,0,0,0,0,0,-1,1,1,1,-1,-1,1,-1],
  #[0,0,0,0,0,0,0,0,1,-1,-1,-1,1,1,-1,1],
  #[-4,-4,-4,-4,-4,-4,1,1,1,1,1,1,1,1,6,6],
  #[7,13,-10,10,-13,-7,11,-11,-6,6,0,-6,6,0,0,0],
  #[-7,-13,10,-10,13,7,-11,11,6,-6,0,6,-6,0,0,0],
  #[-2,13,-17,-17,13,-2,-17,-17,-2,-2,-2,-2,-2,-2,13,13],
  #[-1,3,5,-5,-3,1,-1,1,2,-2,0,2,-2,0,0,0],
  #[1,-3,-5,5,3,-1,1,-1,-2,2,0,-2,2,0,0,0],
  #[1,-14,1,1,-14,1,-14,-14,1,1,16,1,1,16,16,16],
  #[-3,4,-1,1,-4,3,3,-3,3,-3,0,3,-3,0,0,0],
  #[3,-4,1,-1,4,-3,-3,3,-3,3,0,-3,3,0,0,0],
  #[-61,-31,-61,-61,-31,-61,29,29,-1,-1,14,-1,-1,14,59,59],
  #[-5,-14,-15,15,14,5,-5,5,-4,4,0,-4,4,0,0,0],
  #[5,14,15,-15,-14,-5,5,-5,4,-4,0,4,-4,0,0,0],
  #[-5,0,-4,4,0,5,3,-3,0,0,0,0,0,0,0,0],
  #[5,0,4,-4,0,-5,-3,3,0,0,0,0,0,0,0,0],
  #[1,1,1,1,1,1,1,1,1,1,7,1,1,-11,7,-11],
  #[1,1,1,1,1,1,1,1,1,1,-11,1,1,7,-11,7],
  #[4,2,-5,5,-2,-4,1,-1,-1,1,0,-1,1,0,0,0],
  #[-4,-2,5,-5,2,4,-1,1,1,-1,0,1,-1,0,0,0],
  #[0,0,0,0,0,0,0,0,-1,-2,0,1,2,0,0,0],
  #[0,0,0,0,0,0,0,0,2,1,0,-2,-1,0,0,0],
  #[0,0,0,0,0,0,0,0,1,2,0,-1,-2,0,0,0],
  #[0,0,0,0,0,0,0,0,-2,-1,0,2,1,0,0,0],
  #[2,77,-58,-58,77,2,-43,-43,17,17,2,17,17,2,2,2],
  #[-7,15,9,-9,-15,7,11,-11,4,-4,0,4,-4,0,0,0],
  #[7,-15,-9,9,15,-7,-11,11,-4,4,0,-4,4,0,0,0]
]
private def lowTerms : Array (Nat × Nat × Nat) := #[
  (47,47,7131059383446187883803701660244960),
  (16,27,8320375943397798240275349840620877312),
  (19,29,8320375943397798240275349840620877312),
  (16,42,8320375943397798240275349840620877312),
  (19,37,8320375943397798240275349840620877312),
  (17,26,3120220291197536179531507217345084784),
  (20,28,3120220291197536179531507217345084784),
  (17,41,3120220291197536179531507217345084784),
  (20,36,3120220291197536179531507217345084784),
  (33,40,29775972362544268210845606380241823704),
  (34,44,29775972362544268210845606380241823704),
  (48,48,14401625933883743767553415464585784),
  (22,31,23727590564159790533669264692895372256),
  (25,32,23727590564159790533669264692895372256),
  (22,38,23727590564159790533669264692895372256),
  (25,39,23727590564159790533669264692895372256),
  (49,49,32985426797003920980867829037161371000),
  (50,50,32985426797003920980867829037161371000),
  (30,40,129921619961719389403111095120661376832),
  (30,44,129921619961719389403111095120661376832),
  (34,43,129921619961719389403111095120661376832),
  (33,43,129921619961719389403111095120661376832),
  (51,51,67437281440838440170185817259078084),
  (13,33,321064553712488493665080477137876130440),
  (13,34,321064553712488493665080477137876130440),
  (10,44,321064553712488493665080477137876130440),
  (10,40,321064553712488493665080477137876130440),
  (52,52,518697624245535484601592825562214456),
  (26,28,1194706942999869903330924868831911504),
  (36,41,1194706942999869903330924868831911504),
  (53,53,211133527805988315451731907300726004),
  (26,36,28331569149697525379655912691059013896),
  (28,41,28331569149697525379655912691059013896),
  (26,46,4964228154475359743622899676114881460),
  (28,46,4964228154475359743622899676114881460),
  (41,46,4964228154475359743622899676114881460),
  (36,46,4964228154475359743622899676114881460),
  (54,54,115657194428399085392312237105965761300),
  (55,55,115657194428399085392312237105965761300),
  (33,46,34354043175355607448704832424834788720),
  (34,46,34354043175355607448704832424834788720),
  (44,46,34354043175355607448704832424834788720),
  (40,46,34354043175355607448704832424834788720),
  (22,26,13000292454659145039007058918040254280),
  (25,28,13000292454659145039007058918040254280),
  (22,41,13000292454659145039007058918040254280),
  (25,36,13000292454659145039007058918040254280),
  (5,27,48190684173653803074415553528738397360),
  (0,29,48190684173653803074415553528738397360),
  (5,42,48190684173653803074415553528738397360),
  (0,37,48190684173653803074415553528738397360),
  (56,56,14148703720395774722560548755330473536),
  (57,57,23528643013945003104829943694009000),
  (58,58,23528643013945003104829943694009000),
  (23,27,24970606077198314844292286072626683840),
  (24,29,24970606077198314844292286072626683840),
  (23,42,24970606077198314844292286072626683840),
  (24,37,24970606077198314844292286072626683840),
  (59,59,247347236780525120516300186801307968),
  (32,37,74291734283257132186955052728898000),
  (31,42,74291734283257132186955052728898000),
  (29,39,74291734283257132186955052728898000),
  (27,38,74291734283257132186955052728898000),
  (30,33,19921746740699009124923588582343557904),
  (30,34,19921746740699009124923588582343557904),
  (43,44,19921746740699009124923588582343557904),
  (40,43,19921746740699009124923588582343557904),
  (60,60,2301483631220104612880778641524686600),
  (61,61,2301483631220104612880778641524686600),
  (62,62,188299655142208821444014495996743060),
  (63,63,3053688119170093198198372735427909400),
  (64,64,3053688119170093198198372735427909400),
  (65,65,32366493321044436147398681544414280),
  (24,26,18680299021095994603874280564223402392),
  (23,28,18680299021095994603874280564223402392),
  (24,41,18680299021095994603874280564223402392),
  (23,36,18680299021095994603874280564223402392),
  (1,26,195742179952423626531858437734450607880),
  (4,28,195742179952423626531858437734450607880),
  (1,41,195742179952423626531858437734450607880),
  (4,36,195742179952423626531858437734450607880),
  (21,31,26689972795365001573704703388380921944),
  (18,32,26689972795365001573704703388380921944),
  (21,38,26689972795365001573704703388380921944),
  (18,39,26689972795365001573704703388380921944),
  (33,34,114295743447049387197404884132198310592),
  (40,44,114295743447049387197404884132198310592),
  (66,66,2981012321344229673770058650519377500),
  (67,67,2981012321344229673770058650519377500),
  (3,31,176217333753653148020483080383556362120),
  (2,32,176217333753653148020483080383556362120),
  (3,38,176217333753653148020483080383556362120),
  (2,39,176217333753653148020483080383556362120),
  (68,68,8611941420232723649270749086343756800),
  (69,69,8611941420232723649270749086343756800),
  (34,36,1096779748955077629583432814848392000),
  (33,41,1096779748955077629583432814848392000),
  (28,40,1096779748955077629583432814848392000),
  (26,44,1096779748955077629583432814848392000),
  (16,33,13371885605287320917548362530246715744),
  (19,34,13371885605287320917548362530246715744),
  (16,44,13371885605287320917548362530246715744),
  (19,40,13371885605287320917548362530246715744),
  (70,70,1552718441699521408932415317923890750),
  (71,71,1552718441699521408932415317923890750),
  (72,72,6991565953123504397032580273915783700),
  (73,73,6991565953123504397032580273915783700),
  (74,74,109142291967388721110077660962832337200),
  (75,75,109142291967388721110077660962832337200),
  (76,76,109142291967388721110077660962832337200),
  (77,77,109142291967388721110077660962832337200),
  (18,27,21869045764109504876524871795116848192),
  (21,29,21869045764109504876524871795116848192),
  (18,42,21869045764109504876524871795116848192),
  (21,37,21869045764109504876524871795116848192),
  (78,78,24804192720566423417544421113896820),
  (79,79,263520578033602271948266365328816950),
  (80,80,263520578033602271948266365328816950),
  (20,27,10413862408243774704894779560937970312),
  (17,29,10413862408243774704894779560937970312),
  (20,42,10413862408243774704894779560937970312),
  (17,37,10413862408243774704894779560937970312),
  (27,46,19534732404680711958622554627266228820),
  (29,46,19534732404680711958622554627266228820),
  (42,46,19534732404680711958622554627266228820),
  (37,46,19534732404680711958622554627266228820),
  (30,38,3161868057480630461801334113949306624),
  (30,39,3161868057480630461801334113949306624),
  (31,43,3161868057480630461801334113949306624),
  (32,43,3161868057480630461801334113949306624)
]

private def highRows : Array (Array Int) := #[
  #[7,-9,9,9,-9,7,6,6,1,1,-3,1,1,-3,-8,-8],
  #[6,-6,-1,-1,-6,6,-8,-8,7,7,-9,7,7,-9,2,2],
  #[0,0,0,0,0,0,0,0,-16,-16,0,16,16,0,0,0],
  #[0,0,0,0,0,0,0,0,16,16,0,-16,-16,0,0,0],
  #[0,1,-1,-1,1,0,-1,-1,0,0,0,0,0,0,1,1],
  #[0,0,0,0,0,0,0,0,4,-4,-17,-4,4,17,0,0],
  #[0,0,0,0,0,0,0,0,-4,4,17,4,-4,-17,0,0],
  #[-5,-14,-15,15,14,5,-5,5,-4,4,0,-4,4,0,0,0],
  #[5,14,15,-15,-14,-5,5,-5,4,-4,0,4,-4,0,0,0],
  #[3,-1,6,6,-1,3,-2,-2,-1,-1,1,-1,-1,1,-2,-2],
  #[-3,13,12,-12,-13,3,3,-3,-1,1,0,-1,1,0,0,0],
  #[3,-13,-12,12,13,-3,-3,3,1,-1,0,1,-1,0,0,0],
  #[1,1,-10,10,-1,-1,14,-14,2,-2,0,2,-2,0,0,0],
  #[-1,-1,10,-10,1,1,-14,14,-2,2,0,-2,2,0,0,0],
  #[-2,-3,-4,-4,-3,-2,-12,-12,4,4,-1,4,4,-1,10,10],
  #[-9,-10,-9,9,10,9,-3,3,-4,4,0,-4,4,0,0,0],
  #[9,10,9,-9,-10,-9,3,-3,4,-4,0,4,-4,0,0,0],
  #[2,-3,1,1,-3,2,-5,-5,1,1,0,1,1,0,4,4],
  #[0,0,0,0,0,0,0,0,3,-3,-16,-3,3,16,5,-5],
  #[0,0,0,0,0,0,0,0,-3,3,16,3,-3,-16,-5,5],
  #[-1,-1,0,0,-1,-1,0,0,0,0,1,0,0,1,1,1],
  #[-1,5,4,-4,-5,1,3,-3,1,-1,0,1,-1,0,0,0],
  #[1,-5,-4,4,5,-1,-3,3,-1,1,0,-1,1,0,0,0],
  #[-1,4,-8,8,-4,1,15,-15,3,-3,0,3,-3,0,0,0],
  #[1,-4,8,-8,4,-1,-15,15,-3,3,0,-3,3,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1],
  #[-13,-3,-2,-2,-3,-13,3,3,-2,-2,7,-2,-2,7,8,8],
  #[-4,-4,1,1,-4,-4,3,3,0,0,2,0,0,2,1,1],
  #[0,-13,-8,8,13,0,-8,8,-1,1,0,-1,1,0,0,0],
  #[0,13,8,-8,-13,0,8,-8,1,-1,0,1,-1,0,0,0],
  #[-4,-4,-1,-1,-4,-4,2,2,0,0,2,0,0,2,3,3],
  #[-8,-13,8,8,-13,-8,-5,-5,-1,-1,9,-1,-1,9,11,11],
  #[0,0,0,0,0,0,0,0,-3,3,11,3,-3,-11,-13,13],
  #[0,0,0,0,0,0,0,0,3,-3,-11,-3,3,11,13,-13],
  #[-12,-7,-12,-12,-7,-12,6,6,1,1,4,1,1,4,12,12],
  #[2,14,-8,-8,14,2,-4,-4,-1,-1,-4,-1,-1,-4,0,0],
  #[-9,0,-10,10,0,9,11,-11,-2,2,0,-2,2,0,0,0],
  #[9,0,10,-10,0,-9,-11,11,2,-2,0,2,-2,0,0,0]
]
private def highTerms : Array (Nat × Nat × Nat) := #[
  (47,47,43388),
  (48,48,26504),
  (49,49,94916),
  (50,50,94916),
  (51,51,12052692),
  (1,26,25210301),
  (4,28,25210301),
  (1,41,25210301),
  (4,36,25210301),
  (52,52,157404),
  (53,53,157404),
  (18,19,37444),
  (16,21,37444),
  (10,22,10779980),
  (10,25,10779980),
  (13,22,10779980),
  (13,25,10779980),
  (31,36,22860),
  (32,41,22860),
  (28,38,22860),
  (26,39,22860),
  (54,54,219610),
  (55,55,219610),
  (7,26,22312750),
  (6,28,22312750),
  (7,41,22312750),
  (6,36,22312750),
  (56,56,515816),
  (30,40,3961229),
  (30,44,3961229),
  (34,43,3961229),
  (33,43,3961229),
  (57,57,46632),
  (58,58,46632),
  (59,59,41458),
  (60,60,41458),
  (61,61,615428),
  (62,62,146046),
  (63,63,146046),
  (1,31,10939499),
  (4,32,10939499),
  (1,38,10939499),
  (4,39,10939499),
  (3,31,13964712),
  (2,32,13964712),
  (3,38,13964712),
  (2,39,13964712),
  (64,64,1078452),
  (26,36,259206),
  (28,41,259206),
  (21,31,2940543),
  (18,32,2940543),
  (21,38,2940543),
  (18,39,2940543),
  (65,65,164600),
  (66,66,164600),
  (33,40,16190052),
  (34,44,16190052),
  (67,67,5284780),
  (68,68,809884),
  (69,69,809884),
  (70,70,103954),
  (71,71,103954),
  (72,72,34103504),
  (73,73,34103504),
  (74,74,368136),
  (75,75,2416816),
  (35,43,727810),
  (30,45,727810),
  (5,26,19002325),
  (0,28,19002325),
  (5,41,19002325),
  (0,36,19002325),
  (0,27,2398600),
  (5,29,2398600),
  (0,42,2398600),
  (5,37,2398600),
  (76,76,6832),
  (77,77,6832),
  (16,27,962023),
  (19,29,962023),
  (16,42,962023),
  (19,37,962023),
  (14,46,33018896),
  (15,46,33018896),
  (78,78,2546284),
  (79,79,14244),
  (19,26,386573),
  (16,28,386573),
  (19,41,386573),
  (16,36,386573),
  (18,33,4583138),
  (21,34,4583138),
  (18,44,4583138),
  (21,40,4583138),
  (80,80,112066),
  (81,81,112066),
  (3,26,1290154),
  (2,28,1290154),
  (3,41,1290154),
  (2,36,1290154),
  (82,82,76204),
  (0,46,38218446),
  (5,46,38218446),
  (83,83,266128),
  (84,84,90376),
  (85,85,90376),
  (22,30,3315920),
  (25,30,3315920),
  (22,43,3315920),
  (25,43,3315920)
]

private def active (r : Nat) (z : V) : Bool := masks[r-16]!.testBit (index z)
private def guardCoeff (z : V) : Int :=
  if [8,9,11,12].contains (index z) then -3 else 1

private def row (s : Bool) (r : Nat) (z : V) : Int :=
  if r < 16 then (if index z = r then 1 else 0)
  else if r < 46 then (if active r z then -3 else 2)
  else if r = 46 then (if s then -guardCoeff z else guardCoeff z)
  else if s then (highRows[r-47]!)[index z]! else (lowRows[r-47]!)[index z]!

private abbrev T := Fin 260
private def term (s : Bool) (t : T) : Nat × Nat × Nat :=
  if s then highTerms[t.val/2]?.getD (0,0,0) else lowTerms[t.val/2]!
private def weight (s : Bool) (t : T) : Nat := (term s t).2.2
private def left (s : Bool) (t : T) : Nat :=
  let e := term s t
  if t.val%2=0 then e.1 else e.2.1
private def right (s : Bool) (t : T) : Nat :=
  let e := term s t
  if t.val%2=0 then e.2.1 else e.1

set_option maxRecDepth 20000 in
private theorem signCases : ∀ s : Bool, ∀ t : T,
    (left s t ≤ 46 ∧ right s t ≤ 46) ∨ left s t = right s t := by decide +kernel
private def chosenSet (r : Nat) : Finset V := Finset.univ.filter (fun z => active r z = true)

set_option maxRecDepth 20000 in
private theorem sets_independent : ∀ k : Fin 30, ∀ u ∈ chosenSet (16+k.val),
    ∀ v ∈ chosenSet (16+k.val), ¬adj u v := by decide +kernel


private noncomputable def evalRow (w : V → ℝ) (s : Bool) (r : Nat) : ℝ := ∑ i, (row s r i : ℝ) * w i

private theorem guard_flip (w : V → ℝ) : evalRow w true 46 = -evalRow w false 46 := by
  unfold evalRow
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [row]

private theorem eval_nonneg (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ x ∈ I, w x) ≤ 2/5)
    (s : Bool) (side : 0 ≤ evalRow w s 46)
    (r : Nat) (hr : r ≤ 46) : 0 ≤ evalRow w s r := by
  by_cases he : r = 46
  · simpa only [he] using side
  have hr' : r < 46 := by omega
  by_cases hi : r < 16
  · apply Finset.sum_nonneg
    intro i _
    by_cases hz : index i=r <;> simp [row, hi, hz, hw]
  · let k : Fin 30 := ⟨r-16, by omega⟩
    have eq : 16+k.val = r := by dsimp [k]; omega
    have small := hind _ (sets_independent k)
    rw [eq] at small
    have val (i : V) : (row s r i : ℝ) * w i =
        2*w i - 5*(if active r i = true then w i else 0) := by
      cases h : active r i <;> simp [row,hi,hr',h] <;> ring
    have mass : (∑ i, if active r i = true then w i else 0) = ∑ i ∈ chosenSet r, w i := by
      simp only [chosenSet,Finset.sum_filter]
    unfold evalRow
    simp_rw [val]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn, mass]
    linarith only [small]

private theorem product_nonneg (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ x ∈ I, w x) ≤ 2/5)
    (s : Bool) (side : 0 ≤ evalRow w s 46) (t : T) :
      0 ≤ evalRow w s (left s t) * evalRow w s (right s t) := by
  rcases signCases s t with h | h
  · exact mul_nonneg (eval_nonneg w hw hn hind s side _ h.1)
      (eval_nonneg w hw hn hind s side _ h.2)
  · rw [h]
    exact mul_self_nonneg _

private def scale (s : Bool) : Int := if s then 800000000 else 6368833312259047450690562700338274066000
private def floorValue (s : Bool) : Int := if s then 212450904 else 1570978883690565037837005466083440936280
private def coefficient (s : Bool) (u v : V) : Int :=
  (if adj u v then scale s else 0) - floorValue s

set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem integer_table : ∀ s : Bool, ∀ u v : V, (∑ t : T,
    (weight s t : Int) * row s (left s t) u * row s (right s t) v) ≤ coefficient s u v := by
  decide +kernel

private theorem weighted_lower {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]
    (K : I → J → ℝ) (L : T → I → ℝ) (R : T → J → ℝ) (a : T → ℝ)
    (x : I → ℝ) (y : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (entries : ∀ i j, (∑ t, a t * L t i * R t j) ≤ K i j)
    : (∑ t, a t * (∑ i, L t i * x i) * (∑ j, R t j * y j)) ≤ ∑ i, ∑ j, K i j * x i * y j := by
  classical
  have expansion :
      (∑ t, a t * (∑ i, L t i * x i) * (∑ j, R t j * y j)) =
      ∑ i, ∑ j, (∑ t, a t * L t i * R t j) * x i * y j := by
    calc
      _ = ∑ t, ∑ i, ∑ j, (a t * L t i * R t j) * x i * y j := by
        apply Finset.sum_congr rfl
        intro t _
        calc
          a t * (∑ i, L t i * x i) * (∑ j, R t j * y j) =
              (∑ i, a t * (L t i * x i)) * (∑ j, R t j * y j) := by
                rw [← Finset.mul_sum]
          _ = ∑ i, (a t * (L t i * x i)) * (∑ j, R t j * y j) := by
                rw [Finset.sum_mul]
          _ = _ := by
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j _
                ring
      _ = ∑ i, ∑ t, ∑ j, (a t * L t i * R t j) * x i * y j := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ t, (a t * L t i * R t j) * x i * y j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [Finset.sum_mul]
  calc
    _ = _ := expansion
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (entries i j) (hx i)) (hy j)

private theorem side_gap (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) → (∑ i ∈ I, w i) ≤ 2/5)
    (s : Bool) (side : 0 ≤ evalRow w s 46) :
    (∑ t : T, (weight s t : ℝ) * evalRow w s (left s t) * evalRow w s (right s t)) ≤
    (scale s : ℝ) * energy w - (floorValue s : ℝ) := by
  have entries (i j : V) : (∑ t : T, (weight s t : ℝ) * (row s (left s t) i : ℝ) *
      (row s (right s t) j : ℝ)) ≤ (coefficient s i j : ℝ) := by
    exact_mod_cast integer_table s i j
  have h := weighted_lower
    (fun i j => (coefficient s i j : ℝ)) (fun t i => (row s (left s t) i : ℝ))
    (fun t j => (row s (right s t) j : ℝ)) (fun t => (weight s t : ℝ)) w w hw hw entries
  have single (i j : V) : (coefficient s i j : ℝ) * w i * w j =
      (scale s : ℝ) * (if adj i j then w i * w j else 0) - (floorValue s : ℝ) * (w i * w j) := by
    by_cases a : adj i j <;> simp [coefficient, a] <;> ring
  have whole : (∑ i, ∑ j, (coefficient s i j : ℝ) * w i * w j) =
      (scale s : ℝ) * energy w - (floorValue s : ℝ) * (∑ i, ∑ j, w i * w j) := by
    simp_rw [single]
    simp only [energy, Finset.sum_sub_distrib, Finset.mul_sum]
  have mass : (∑ i : V, ∑ j : V, w i * w j) = 1 := by
    simp only [← Finset.mul_sum, hn, mul_one]
  rw [whole, mass, mul_one] at h
  exact h

private theorem side_bound (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) → (∑ i ∈ I, w i) ≤ 2/5)
    (s : Bool) (side : 0 ≤ evalRow w s 46) :
    (floorValue s : ℝ) ≤ (scale s : ℝ) * energy w := by
  have h := side_gap w hw hn hind s side
  have nonneg : 0 ≤ ∑ t : T, (weight s t : ℝ) * evalRow w s (left s t) * evalRow w s (right s t) := by
    apply Finset.sum_nonneg
    intro t _
    rw [mul_assoc]
    exact mul_nonneg (Nat.cast_nonneg _) (product_nonneg w hw hn hind s side t)
  linarith only [h,nonneg]

/-- Sharp lower bound for ordered edge density under the closed independence
condition. The two computational cases concern the mass on vertices 8,9,11,12. -/
theorem minimum_bound (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) → (∑ i ∈ I, w i) ≤ 2/5) :
    (37 : ℝ)/150 ≤ energy w := by
  by_cases hs : 0 ≤ evalRow w false 46
  · have h := side_bound w hw hn hind false hs
    norm_num [scale, floorValue] at h
    linarith only [h]
  · have ht : 0 ≤ evalRow w true 46 := by rw [guard_flip]; linarith only [lt_of_not_ge hs]
    have h := side_bound w hw hn hind true ht
    norm_num [scale, floorValue] at h
    linarith only [h]


/-- Numerators of the attaining weight in the registered vertex order. -/
def numerator (v : V) : Nat := (#[2,3,2,2,3,2,3,3,0,0,1,0,0,1,4,4] : Array Nat)[index v]!
private def chosen (k : Fin 15) : T := ⟨(#[0,22,32,44,54,60,74,102,104,134,140,174,186,206,214] : Array Nat)[k.val]! % 260,
  Nat.mod_lt _ (by decide)⟩
private def combinations : Array (Array Int) := #[
  #[-356004,420732,0,194184,-1262196,-32364,0,-7281900,-128205,-4174155,1898100,-471195,-3604725,0,0],
  #[420732,-388368,0,695826,-1229832,-16182,0,1747656,1325340,6060600,439560,1371960,-992340,0,0],
  #[307458,-145638,0,485460,-1958022,-679644,0,5145876,-572760,-452880,-2717280,-1405260,2324340,0,0],
  #[307458,-145638,0,485460,-1958022,-679644,0,5145876,572760,452880,2717280,1405260,-2324340,0,0],
  #[420732,-388368,0,695826,-1229832,-16182,0,1747656,-1325340,-6060600,-439560,-1371960,992340,0,0],
  #[-356004,420732,0,194184,-1262196,-32364,0,-7281900,128205,4174155,-1898100,471195,3604725,0,0],
  #[-113274,242730,0,388368,-1925658,-64728,0,-3786588,-977355,-7560765,-459540,-2659005,3078585,0,0],
  #[-113274,242730,0,388368,-1925658,-64728,0,-3786588,977355,7560765,459540,2659005,-3078585,0,0],
  #[-129456,-64728,0,-1048234,3187854,230144,-11974680,4083258,-554445,-2422575,3426570,-54945,-2292705,1330520,-5987340],
  #[-129456,-64728,0,-1247812,3187854,30566,5987340,6478194,554445,2422575,-3426570,54945,2292705,-665260,-5987340],
  #[-372186,113274,-8981010,-577158,4450050,1526502,-8981010,-12783780,0,0,0,0,0,1995780,0],
  #[-129456,-64728,0,-1314338,3187854,-35960,11974680,7276506,-554445,-2422575,3426570,-54945,-2292705,-1330520,5987340],
  #[-129456,-64728,0,-1114760,3187854,163618,-5987340,4881570,554445,2422575,-3426570,54945,2292705,665260,5987340],
  #[-372186,113274,8981010,-976314,4450050,1127346,8981010,-7993908,0,0,0,0,0,-1995780,0],
  #[372186,-113274,8981010,1375470,-4450050,-728190,8981010,3204036,0,0,0,0,0,0,0],
  #[372186,-113274,-8981010,1375470,-4450050,-728190,-8981010,3204036,0,0,0,0,0,0,0]
]
private def multiplier (v : V) (k : Fin 15) : Int := (combinations[index v]!)[k.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem selected_squares : ∀ k : Fin 15,
    0 < weight false (chosen k) ∧ left false (chosen k) = right false (chosen k) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem coordinate_table : ∀ i j : V, (∑ k : Fin 15,
    multiplier j k * row false (left false (chosen k)) i) =
      1197468 * ((if i=j then (30 : Int) else 0) - (numerator j : Int)) := by
  decide +kernel

private theorem square_zero (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) → (∑ i ∈ I, w i) ≤ 2/5)
    (hs : 0 ≤ evalRow w false 46) (value : energy w ≤ 37/150) (k : Fin 15) :
    evalRow w false (left false (chosen k)) = 0 := by
  have gap := side_gap w hw hn hind false hs
  have den : 0 < (weight false (chosen k) : ℝ) := by exact_mod_cast (selected_squares k).1
  have point : (weight false (chosen k) : ℝ) * evalRow w false (left false (chosen k)) *
      evalRow w false (right false (chosen k)) ≤
      ∑ t : T, (weight false t : ℝ) * evalRow w false (left false t) * evalRow w false (right false t) :=
    Finset.single_le_sum (f := fun t : T => (weight false t : ℝ) *
        evalRow w false (left false t) * evalRow w false (right false t))
      (fun t _ => by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) (product_nonneg w hw hn hind false hs t))
      (Finset.mem_univ (chosen k))
  rw [← (selected_squares k).2, mul_assoc] at point
  norm_num [scale, floorValue] at gap
  by_contra bad
  have pos := mul_pos den (mul_self_pos.mpr bad)
  linarith only [point,gap,value,pos]

/-- Every attaining weight equals the same normalized integer vector. -/
theorem attaining_weights (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) → (∑ i ∈ I, w i) ≤ 2/5)
    (value : energy w ≤ 37/150) (j : V) : w j = (numerator j : ℝ)/30 := by
  classical
  have hs : 0 ≤ evalRow w false 46 := by
    by_contra nh
    have ht : 0 ≤ evalRow w true 46 := by rw [guard_flip]; linarith only [lt_of_not_ge nh]
    have high := side_bound w hw hn hind true ht
    norm_num [scale,floorValue] at high
    linarith only [high,value]
  have zero := square_zero w hw hn hind hs value
  have tbl (i : V) : (∑ k : Fin 15, (multiplier j k : ℝ) *
      (row false (left false (chosen k)) i : ℝ)) =
      1197468 * ((if i=j then (30 : ℝ) else 0) - (numerator j : ℝ)) := by
    exact_mod_cast coordinate_table i j
  have equation : (∑ i : V, (1197468 * ((if i=j then (30 : ℝ) else 0) -
      (numerator j : ℝ))) * w i) = 0 := by
    simp_rw [← tbl, Finset.sum_mul]
    rw [Finset.sum_comm]
    have term (k : Fin 15) : (∑ i : V, (multiplier j k : ℝ) *
        (row false (left false (chosen k)) i : ℝ) * w i) =
        (multiplier j k : ℝ) * evalRow w false (left false (chosen k)) := by
      simp only [evalRow, Finset.mul_sum, mul_assoc]
    simp_rw [term,zero,mul_zero]
    simp
  have rew (i : V) : (1197468 * ((if i=j then (30 : ℝ) else 0) -
      (numerator j : ℝ))) * w i =
      (if i=j then (35924040 : ℝ)*w j else 0) -
      (1197468*(numerator j : ℝ))*w i := by
    by_cases hij : i=j <;> simp [hij] <;> ring
  simp_rw [rew] at equation
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hn, mul_one] at equation
  simp at equation
  linarith only [equation]


/-- The unique minimizer, with the normalization used by the reduction. -/
noncomputable def extremal (i : V) : ℝ := (numerator i : ℝ) / 30

private def supportSet : Finset V := Finset.univ.filter fun i => 0 < numerator i
private def tightSet : Finset V := Finset.univ.filter fun i =>
  [4,5,6,14].contains (index i) = true

set_option maxRecDepth 200000 in
set_option maxHeartbeats 300000000 in
private theorem support_bound : ∀ S ∈ supportSet.powerset,
    (∀ u ∈ S, ∀ v ∈ S, ¬adj u v) → (∑ i ∈ S, numerator i) ≤ 12 := by
  decide +kernel

private theorem tight_independent : ∀ u ∈ tightSet, ∀ v ∈ tightSet, ¬adj u v := by decide +kernel
private theorem tight_weight : (∑ i ∈ tightSet, numerator i) = 12 := by decide +kernel
private theorem total_weight : (∑ i : V, numerator i) = 30 := by decide +kernel
private theorem ordered_numerator : (∑ i : V, ∑ j : V,
    if adj i j then numerator i * numerator j else 0) = 222 := by decide +kernel

theorem extremal_admissible :
    (∀ i, 0 ≤ extremal i) ∧ (∑ i, extremal i) = 1 ∧
      ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) → (∑ i ∈ I, extremal i) ≤ 2/5 := by
  classical
  refine ⟨fun i => by dsimp [extremal]; positivity, ?_, ?_⟩
  · have e : (∑ i : V, (numerator i : ℝ)) = 30 := by exact_mod_cast total_weight
    simp only [extremal, ← Finset.sum_div, e]
    norm_num
  · intro I hi
    let S := I.filter fun i => 0 < numerator i
    have retained : S ⊆ supportSet := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
    have independent : ∀ u ∈ S, ∀ v ∈ S, ¬adj u v := fun u hu v hv =>
      hi u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
    have bound := support_bound S (Finset.mem_powerset.mpr retained) independent
    have trim : (∑ i ∈ I, numerator i) = ∑ i ∈ S, numerator i := by
      dsimp [S]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0 < numerator i
      · simp only [if_pos h]
      · have eq : numerator i = 0 := by omega
        simp [eq]
    have b : (∑ i ∈ I, (numerator i : ℝ)) ≤ 12 := by
      exact_mod_cast (show (∑ i ∈ I, numerator i) ≤ 12 by rw [trim]; exact bound)
    simp only [extremal, ← Finset.sum_div]
    linarith only [b]

theorem extremal_energy : energy extremal = 37/150 := by
  classical
  have sum : (∑ i : V, ∑ j : V, ((if adj i j then numerator i * numerator j else 0 : Nat) : ℝ)) = 222 := by
    exact_mod_cast ordered_numerator
  have entry (i j : V) : (if adj i j then extremal i * extremal j else 0) =
      ((if adj i j then numerator i * numerator j else 0 : Nat) : ℝ)/900 := by
    by_cases h : adj i j <;> simp [h,extremal] <;> ring
  unfold energy
  simp_rw [entry]
  rw [show (∑ i : V, ∑ j : V, ((if adj i j then numerator i * numerator j else 0 : Nat) : ℝ)/900) =
      (∑ i : V, ∑ j : V, ((if adj i j then numerator i * numerator j else 0 : Nat) : ℝ))/900 by
        simp only [Finset.sum_div]]
  rw [sum]
  norm_num

theorem strict_independence_bound (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) → (∑ i ∈ I, w i) < 2/5) :
    (37 : ℝ)/150 < energy w := by
  by_contra bad
  have equal : w = extremal := funext (attaining_weights w hw hn (fun I hI => (hind I hI).le) (le_of_not_gt bad))
  have h := hind tightSet tight_independent
  have bound : (∑ i ∈ tightSet, (numerator i : ℝ)) = 12 := by exact_mod_cast tight_weight
  rw [equal] at h
  norm_num [extremal, ← Finset.sum_div, bound] at h

end W160SharpDensity

#print axioms W160SharpDensity.minimum_bound

#print axioms W160SharpDensity.attaining_weights

#print axioms W160SharpDensity.extremal_admissible
#print axioms W160SharpDensity.extremal_energy
#print axioms W160SharpDensity.strict_independence_bound
