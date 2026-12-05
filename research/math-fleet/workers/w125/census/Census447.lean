import OMAStatements.S_oeis_a087597

/-! The first 137 pairs follow the checked W109 census, crediting Robert Israel, yantisj2 and W07. W125 extended the continuous input census through 447213595499. Sean A. Irvine had published the minimum at 23 digits. Twelve independently compared scientific shards and the earlier complete prefix supply the finite enumeration. This file proves membership and distinctness for all 147 entries. The auxiliary run theorems have exact finite witnesses. -/

namespace A087597.W125.Census447
open OMA.S_oeis_a087597

private def tri (n : ℕ) := n*(n+1)/2

private def pairs : List (ℕ × ℕ) := [
  (0, 0),
  (1, 0),
  (2, 0),
  (3, 0),
  (4, 1),
  (6, 1),
  (7, 3),
  (8, 2),
  (9, 1),
  (10, 0),
  (11, 0),
  (12, 1),
  (14, 5),
  (18, 11),
  (30, 6),
  (32, 8),
  (33, 5),
  (36, 0),
  (66, 4),
  (94, 6),
  (122, 22),
  (183, 102),
  (191, 122),
  (213, 32),
  (299, 29),
  (327, 68),
  (332, 26),
  (406, 113),
  (458, 175),
  (477, 82),
  (816, 2),
  (924, 225),
  (1287, 363),
  (2107, 73),
  (2124, 249),
  (2504, 668),
  (2597, 297),
  (2628, 471),
  (2802, 1162),
  (3299, 449),
  (3514, 1060),
  (3886, 637),
  (5351, 2501),
  (6603, 1888),
  (7790, 2573),
  (8166, 150),
  (8183, 537),
  (8381, 2196),
  (9369, 1741),
  (9602, 2242),
  (11458, 1499),
  (13214, 1685),
  (21028, 1543),
  (27761, 10317),
  (28666, 7975),
  (30079, 5128),
  (33387, 2206),
  (46627, 19066),
  (80307, 14298),
  (81972, 6961),
  (124997, 18502),
  (133894, 16341),
  (140724, 13530),
  (151014, 26169),
  (258141, 7395),
  (279512, 118011),
  (419452, 49541),
  (421647, 5663),
  (668696, 49401),
  (894213, 346952),
  (942532, 27401),
  (1080136, 264625),
  (1367204, 349978),
  (1590424, 533579),
  (1770506, 907096),
  (1880105, 1105858),
  (2112879, 149111),
  (2146385, 516029),
  (3293724, 494209),
  (4435436, 553379),
  (10086597, 3412697),
  (11545452, 219741),
  (12392864, 1502272),
  (12529510, 1705945),
  (14088667, 1201126),
  (14922197, 636257),
  (30181825, 4502482),
  (33296223, 1502481),
  (33339183, 671597),
  (34525893, 9339936),
  (36365398, 3194061),
  (41384435, 7912297),
  (44594551, 3195218),
  (69279085, 17901080),
  (77520367, 24672791),
  (81379933, 6358004),
  (105221307, 6665673),
  (149273100, 8137289),
  (154198809, 37422806),
  (164642423, 66365858),
  (216115306, 45250008),
  (258114656, 6392377),
  (274841466, 89578840),
  (293540672, 52637688),
  (297567602, 22544042),
  (303864886, 71419342),
  (317869089, 105188810),
  (335349418, 53053848),
  (368896618, 75393928),
  (388767910, 63674489),
  (417651263, 55053794),
  (420485620, 29815141),
  (422501870, 58867382),
  (505876343, 174585877),
  (892485685, 351115979),
  (940572192, 64897183),
  (1204024477, 323896082),
  (1243159398, 105360538),
  (1315655564, 205588502),
  (1462958671, 595167933),
  (2142401532, 388721373),
  (3793144181, 1171858583),
  (3944052900, 1431730),
  (4447188406, 447508961),
  (4714797473, 80151966),
  (4760056995, 660266961),
  (5180625475, 2068092910),
  (6180515885, 4240436424),
  (6440963787, 2337223793),
  (6779314567, 1202000251),
  (10629020136, 1575329249),
  (15066149576, 2076059933),
  (15773880023, 4908588626),
  (21099332307, 836637173),
  (21706227903, 4906761133),
  (42787544522, 12980933342),
  (43086780966, 12378385494),
  (66935936095, 6961207863),
  (153373459223, 35090685453),
  (200773471296, 65444725541),
  (287096125820, 78883427201),
  (300550247303, 53875839126),
  (333098297181, 16156362676),
  (333395920254, 6517386142),
  (336350831661, 47147744852),
  (340704889979, 87590868533),
  (361404524126, 49720308273)]

private def witnesses : Finset ℕ := (pairs.map (fun p => tri p.1)).toFinset

set_option maxRecDepth 20000 in
private theorem equations :
    (pairs.all (fun p => decide (a040115 (tri p.1) = tri p.2))) = true := by decide

set_option maxRecDepth 20000 in
private theorem distinct_count : witnesses.card = 147 := by decide

set_option maxRecDepth 20000 in
theorem member_153373459223 : 11761708997091308611476 ∈ a087597Set := by
  exact ⟨⟨153373459223, by decide⟩, ⟨35090685453, by decide⟩⟩

set_option maxRecDepth 20000 in
theorem member_200773471296 : 20154993388223254695456 ∈ a087597Set := by
  exact ⟨⟨200773471296, by decide⟩, ⟨65444725541, by decide⟩⟩

set_option maxRecDepth 20000 in
theorem member_287096125820 : 41212092730570183399110 ∈ a087597Set := by
  exact ⟨⟨287096125820, by decide⟩, ⟨78883427201, by decide⟩⟩

set_option maxRecDepth 20000 in
theorem member_300550247303 : 45165225577097504510556 ∈ a087597Set := by
  exact ⟨⟨300550247303, by decide⟩, ⟨53875839126, by decide⟩⟩

set_option maxRecDepth 20000 in
theorem member_333098297181 : 55477237792607445421971 ∈ a087597Set := by
  exact ⟨⟨333098297181, by decide⟩, ⟨16156362676, by decide⟩⟩

set_option maxRecDepth 20000 in
theorem member_333395920254 : 55576419821172461672385 ∈ a087597Set := by
  exact ⟨⟨333395920254, by decide⟩, ⟨6517386142, by decide⟩⟩

set_option maxRecDepth 20000 in
theorem member_336350831661 : 56565940979691355425291 ∈ a087597Set := by
  exact ⟨⟨336350831661, by decide⟩, ⟨47147744852, by decide⟩⟩

set_option maxRecDepth 20000 in
theorem member_340704889979 : 58039911027971599755210 ∈ a087597Set := by
  exact ⟨⟨340704889979, by decide⟩, ⟨87590868533, by decide⟩⟩

set_option maxRecDepth 20000 in
theorem member_361404524126 : 65306615029550960294001 ∈ a087597Set := by
  exact ⟨⟨361404524126, by decide⟩, ⟨49720308273, by decide⟩⟩

theorem at_least_147 : ∃ s : Finset ℕ, s.card = 147 ∧ ∀ m ∈ s, m ∈ a087597Set := by
  refine ⟨witnesses, distinct_count, ?_⟩
  intro m hm
  have hs : m ∈ pairs.map (fun p => tri p.1) := List.mem_toFinset.mp hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  have h := List.all_eq_true.mp equations p hp
  exact ⟨⟨p.1, rfl⟩, ⟨p.2, of_decide_eq_true h⟩⟩

#print axioms A087597.W125.Census447.member_153373459223
#print axioms A087597.W125.Census447.member_200773471296
#print axioms A087597.W125.Census447.member_287096125820
#print axioms A087597.W125.Census447.member_300550247303
#print axioms A087597.W125.Census447.member_333098297181
#print axioms A087597.W125.Census447.member_333395920254
#print axioms A087597.W125.Census447.member_336350831661
#print axioms A087597.W125.Census447.member_340704889979
#print axioms A087597.W125.Census447.member_361404524126
#print axioms A087597.W125.Census447.at_least_147
private def outputPreimages : List ℕ := [
  3011180, 3011939, 1432838, 1431516, 1436417, 1437791, 1451976, 1438216,
  1439544, 3018660, 3019996, 3019110, 4109333, 1422666, 1421332, 1420003,
  1420882, 1463988, 1426216, 1427532, 3682208, 1428039, 1429372, 3680494,
  4790282, 1411180, 1411901, 1410772, 1413866, 3030306, 1415496, 4140921,
  1472900, 1417100, 1418410, 1419725, 3690071, 3690999, 1400750, 1401610,
  3624180, 1403117, 1484416, 3040827, 1483906, 1482791, 3629601, 1408905,
  1409966, 1409171, 1499225, 1498376, 3053088, 1496422, 3051176, 3059003,
  3050739]

set_option maxRecDepth 20000 in
theorem attainable_output_run (r : Fin 57) :
    ∃ m : ℕ, a040115 m = (787 + r.val) * (787 + r.val + 1) / 2 := by
  refine ⟨outputPreimages.getD r.val 0, ?_⟩
  exact (by decide : ∀ i : Fin 57, a040115 (outputPreimages.getD i.val 0) = (787+i.val)*(787+i.val+1)/2) r

private def consecutiveIndices : List ℕ := [1,3,2,1,0,0,1]

set_option maxRecDepth 20000 in
theorem actual_input_run (r : Fin 7) :
    (6+r.val)*(6+r.val+1)/2 ∈ a087597Set := by
  refine ⟨⟨6+r.val, rfl⟩, ⟨consecutiveIndices.getD r.val 0, ?_⟩⟩
  exact (by decide : ∀ i : Fin 7, a040115 (tri (6+i.val)) = tri (consecutiveIndices.getD i.val 0)) r

#print axioms A087597.W125.Census447.attainable_output_run
#print axioms A087597.W125.Census447.actual_input_run

end A087597.W125.Census447
