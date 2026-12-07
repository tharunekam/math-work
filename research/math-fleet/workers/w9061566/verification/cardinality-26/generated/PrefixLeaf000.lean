module
public import PrefixJoin

@[expose] public section
namespace Erdos28.PrefixCutoff
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cut7_127 : feasible 55 7 ⟨[6, 5, 4, 3, 2, 1, 0], 127, 8191, 15, 6⟩ = false := by decide
theorem cut8_191 : feasible 54 8 ⟨[7, 5, 4, 3, 2, 1, 0], 191, 24575, 14, 6⟩ = false := by decide
theorem cut9_319 : feasible 53 9 ⟨[8, 5, 4, 3, 2, 1, 0], 319, 81919, 13, 5⟩ = false := by decide
theorem cut11_1599 : feasible 51 11 ⟨[10, 9, 5, 4, 3, 2, 1, 0], 1599, 1900543, 17, 7⟩ = false := by decide
theorem cut12_2623 : feasible 50 12 ⟨[11, 9, 5, 4, 3, 2, 1, 0], 2623, 5636095, 16, 7⟩ = false := by decide
theorem cut12_575 : feasible 50 12 ⟨[9, 5, 4, 3, 2, 1, 0], 575, 294911, 12, 5⟩ = false := by decide
theorem cut12_3135 : feasible 50 12 ⟨[11, 10, 5, 4, 3, 2, 1, 0], 3135, 7471103, 16, 7⟩ = false := by decide
theorem cut13_5183 : feasible 49 13 ⟨[12, 10, 5, 4, 3, 2, 1, 0], 5183, 22282239, 15, 6⟩ = false := by decide
theorem cut14_9279 : feasible 48 14 ⟨[13, 10, 5, 4, 3, 2, 1, 0], 9279, 77070335, 14, 6⟩ = false := by decide
theorem cut15_17471 : feasible 47 15 ⟨[14, 10, 5, 4, 3, 2, 1, 0], 17471, 287309823, 13, 5⟩ = false := by decide
theorem cut16_33855 : feasible 46 16 ⟨[15, 10, 5, 4, 3, 2, 1, 0], 33855, 1109393407, 13, 5⟩ = false := by decide
theorem cut18_197695 : feasible 44 18 ⟨[17, 16, 10, 5, 4, 3, 2, 1, 0], 197695, 30274486271, 17, 7⟩ = false := by decide
theorem cut19_328767 : feasible 43 19 ⟨[18, 16, 10, 5, 4, 3, 2, 1, 0], 328767, 90546634751, 16, 6⟩ = false := by decide
theorem cut20_590911 : feasible 42 20 ⟨[19, 16, 10, 5, 4, 3, 2, 1, 0], 590911, 314170146815, 15, 6⟩ = false := by decide
theorem cut21_1115199 : feasible 41 21 ⟨[20, 16, 10, 5, 4, 3, 2, 1, 0], 1115199, 1173734031359, 14, 5⟩ = false := by decide
theorem cut22_2163775 : feasible 40 22 ⟨[21, 16, 10, 5, 4, 3, 2, 1, 0], 2163775, 4542062133247, 14, 5⟩ = false := by decide
theorem cut24_12649535 : feasible 38 24 ⟨[23, 22, 16, 10, 5, 4, 3, 2, 1, 0], 12649535, 123983357804543, 19, 7⟩ = false := by decide
theorem cut25_21038143 : feasible 37 25 ⟨[24, 22, 16, 10, 5, 4, 3, 2, 1, 0], 21038143, 370832845045759, 18, 6⟩ = false := by decide
theorem cut26_37815359 : feasible 36 26 ⟨[25, 22, 16, 10, 5, 4, 3, 2, 1, 0], 37815359, 1286744284594175, 17, 6⟩ = false := by decide
theorem cut27_71369791 : feasible 35 27 ⟨[26, 22, 16, 10, 5, 4, 3, 2, 1, 0], 71369791, 4807417023954943, 16, 5⟩ = false := by decide
theorem cut27_4260927 : feasible 35 27 ⟨[22, 16, 10, 5, 4, 3, 2, 1, 0], 4260927, 17871627354111, 14, 4⟩ = false := by decide
theorem cut13_6207 : feasible 49 13 ⟨[12, 11, 5, 4, 3, 2, 1, 0], 6207, 29622271, 15, 6⟩ = false := by decide
theorem cut14_10303 : feasible 48 14 ⟨[13, 11, 5, 4, 3, 2, 1, 0], 10303, 88604671, 14, 6⟩ = false := by decide
theorem cut15_18495 : feasible 47 15 ⟨[14, 11, 5, 4, 3, 2, 1, 0], 18495, 307232767, 13, 5⟩ = false := by decide
theorem cut16_34879 : feasible 46 16 ⟨[15, 11, 5, 4, 3, 2, 1, 0], 34879, 1147142143, 12, 5⟩ = false := by decide
theorem cut17_67647 : feasible 45 17 ⟨[16, 11, 5, 4, 3, 2, 1, 0], 67647, 4437573631, 11, 4⟩ = false := by decide
theorem cut19_395327 : feasible 43 19 ⟨[18, 17, 11, 5, 4, 3, 2, 1, 0], 395327, 121081167871, 16, 6⟩ = false := by decide
theorem cut20_657471 : feasible 42 20 ⟨[19, 17, 11, 5, 4, 3, 2, 1, 0], 657471, 362152984575, 15, 6⟩ = false := by decide
theorem cut21_1181759 : feasible 41 21 ⟨[20, 17, 11, 5, 4, 3, 2, 1, 0], 1181759, 1256613478399, 14, 5⟩ = false := by decide
theorem cut22_2230335 : feasible 40 22 ⟨[21, 17, 11, 5, 4, 3, 2, 1, 0], 2230335, 4694801907711, 13, 5⟩ = false := by decide
theorem cut23_4327487 : feasible 39 23 ⟨[22, 17, 11, 5, 4, 3, 2, 1, 0], 4327487, 18168248532991, 12, 4⟩ = false := by decide
theorem cut25_25299007 : feasible 37 25 ⟨[24, 23, 17, 11, 5, 4, 3, 2, 1, 0], 25299007, 495932357476351, 18, 6⟩ = false := by decide
theorem cut26_42076223 : feasible 36 26 ⟨[25, 23, 17, 11, 5, 4, 3, 2, 1, 0], 42076223, 1483329232699391, 17, 6⟩ = false := by decide
theorem cut27_75630655 : feasible 35 27 ⟨[26, 23, 17, 11, 5, 4, 3, 2, 1, 0], 75630655, 5146972843409407, 16, 5⟩ = false := by decide
theorem cut28_142739519 : feasible 34 28 ⟨[27, 23, 17, 11, 5, 4, 3, 2, 1, 0], 142739519, 19229659505885183, 15, 5⟩ = false := by decide
theorem cut29_276957247 : feasible 33 29 ⟨[28, 23, 17, 11, 5, 4, 3, 2, 1, 0], 276957247, 74416630595059711, 14, 4⟩ = false := by decide
theorem cut31_1619134527 : feasible 31 31 ⟨[30, 29, 23, 17, 11, 5, 4, 3, 2, 1, 0], 1619134527, 2031337905430986751, 21, 6⟩ = false := by decide
theorem cut32_2692876351 : feasible 30 32 ⟨[31, 29, 23, 17, 11, 5, 4, 3, 2, 1, 0], 2692876351, 6075713376040779775, 20, 6⟩ = false := by decide
theorem cut33_4840359999 : feasible 29 33 ⟨[32, 29, 23, 17, 11, 5, 4, 3, 2, 1, 0], 4840359999, 21081993344901447679, 19, 5⟩ = false := by decide
theorem cut34_9135327295 : feasible 28 34 ⟨[33, 29, 23, 17, 11, 5, 4, 3, 2, 1, 0], 9135327295, 78764669393187110911, 18, 5⟩ = false := by decide
theorem cut34_545392703 : feasible 28 34 ⟨[29, 23, 17, 11, 5, 4, 3, 2, 1, 0], 545392703, 292805478394626047, 16, 4⟩ = false := by decide
theorem cut8_223 : feasible 54 8 ⟨[7, 6, 4, 3, 2, 1, 0], 223, 32767, 13, 5⟩ = false := by decide
theorem cut10_863 : feasible 52 10 ⟨[9, 8, 6, 4, 3, 2, 1, 0], 863, 524287, 17, 6⟩ = false := by decide
theorem cut11_1375 : feasible 51 11 ⟨[10, 8, 6, 4, 3, 2, 1, 0], 1375, 1409023, 18, 5⟩ = false := by decide
theorem cut11_351 : feasible 51 11 ⟨[8, 6, 4, 3, 2, 1, 0], 351, 90111, 13, 4⟩ = false := by decide
theorem cut10_607 : feasible 52 10 ⟨[9, 6, 4, 3, 2, 1, 0], 607, 311295, 12, 4⟩ = false := by decide
theorem cut12_3167 : feasible 50 12 ⟨[11, 10, 6, 4, 3, 2, 1, 0], 3167, 7602175, 15, 5⟩ = false := by decide
theorem cut14_13407 : feasible 48 14 ⟨[13, 12, 10, 6, 4, 3, 2, 1, 0], 13407, 132120575, 19, 6⟩ = false := by decide
theorem cut15_21599 : feasible 47 15 ⟨[14, 12, 10, 6, 4, 3, 2, 1, 0], 21599, 358088703, 21, 5⟩ = false := by decide
theorem cut16_37983 : feasible 46 16 ⟨[15, 12, 10, 6, 4, 3, 2, 1, 0], 37983, 1266679807, 18, 5⟩ = false := by decide
theorem cut16_5215 : feasible 46 16 ⟨[12, 10, 6, 4, 3, 2, 1, 0], 5215, 22413311, 15, 4⟩ = false := by decide
theorem cut14_9311 : feasible 48 14 ⟨[13, 10, 6, 4, 3, 2, 1, 0], 9311, 77332479, 14, 4⟩ = false := by decide
theorem cut16_50271 : feasible 46 16 ⟨[15, 14, 10, 6, 4, 3, 2, 1, 0], 50271, 1933574143, 18, 5⟩ = false := by decide
theorem cut17_83039 : feasible 45 17 ⟨[16, 14, 10, 6, 4, 3, 2, 1, 0], 83039, 5727322111, 18, 4⟩ = false := by decide
theorem cut18_148575 : feasible 44 18 ⟨[17, 14, 10, 6, 4, 3, 2, 1, 0], 148575, 19759366143, 17, 4⟩ = false := by decide
theorem cut19_279647 : feasible 43 19 ⟨[18, 14, 10, 6, 4, 3, 2, 1, 0], 279647, 73308045311, 18, 3⟩ = false := by decide
theorem cut21_1590367 : feasible 41 21 ⟨[20, 19, 14, 10, 6, 4, 3, 2, 1, 0], 1590367, 1951928418303, 20, 5⟩ = false := by decide
theorem cut21_541791 : feasible 41 21 ⟨[19, 14, 10, 6, 4, 3, 2, 1, 0], 541791, 284340256767, 15, 3⟩ = false := by decide
theorem cut17_99423 : feasible 45 17 ⟨[16, 15, 10, 6, 4, 3, 2, 1, 0], 99423, 7625244671, 17, 5⟩ = false := by decide
theorem cut18_164959 : feasible 44 18 ⟨[17, 15, 10, 6, 4, 3, 2, 1, 0], 164959, 22728933375, 17, 6⟩ = false := by decide
theorem cut19_296031 : feasible 43 19 ⟨[18, 15, 10, 6, 4, 3, 2, 1, 0], 296031, 78710308863, 16, 5⟩ = false := by decide
theorem cut20_558175 : feasible 42 20 ⟨[19, 15, 10, 6, 4, 3, 2, 1, 0], 558175, 293718720511, 16, 6⟩ = false := by decide
theorem cut21_1082463 : feasible 41 21 ⟨[20, 15, 10, 6, 4, 3, 2, 1, 0], 1082463, 1135079325695, 15, 4⟩ = false := by decide
theorem cut22_2131039 : feasible 40 22 ⟨[21, 15, 10, 6, 4, 3, 2, 1, 0], 2131039, 4470188539903, 14, 5⟩ = false := by decide
theorem cut22_33887 : feasible 40 22 ⟨[15, 10, 6, 4, 3, 2, 1, 0], 33887, 1111490559, 12, 3⟩ = false := by decide
theorem cut13_6239 : feasible 49 13 ⟨[12, 11, 6, 4, 3, 2, 1, 0], 6239, 29884415, 14, 5⟩ = false := by decide
theorem cut14_10335 : feasible 48 14 ⟨[13, 11, 6, 4, 3, 2, 1, 0], 10335, 88866815, 14, 6⟩ = false := by decide
theorem cut15_18527 : feasible 47 15 ⟨[14, 11, 6, 4, 3, 2, 1, 0], 18527, 307757055, 13, 5⟩ = false := by decide
theorem cut15_2143 : feasible 47 15 ⟨[11, 6, 4, 3, 2, 1, 0], 2143, 4390911, 10, 3⟩ = false := by decide
theorem cut9_415 : feasible 53 9 ⟨[8, 7, 4, 3, 2, 1, 0], 415, 122879, 12, 5⟩ = false := by decide
theorem cut10_671 : feasible 52 10 ⟨[9, 7, 4, 3, 2, 1, 0], 671, 360447, 11, 5⟩ = false := by decide
theorem cut11_1183 : feasible 51 11 ⟨[10, 7, 4, 3, 2, 1, 0], 1183, 1212415, 11, 4⟩ = false := by decide
theorem cut12_2207 : feasible 50 12 ⟨[11, 7, 4, 3, 2, 1, 0], 2207, 4521983, 10, 4⟩ = false := by decide
theorem cut14_12447 : feasible 48 14 ⟨[13, 12, 7, 4, 3, 2, 1, 0], 12447, 119275519, 13, 5⟩ = false := by decide
theorem cut15_20639 : feasible 47 15 ⟨[14, 12, 7, 4, 3, 2, 1, 0], 20639, 355467263, 12, 4⟩ = false := by decide
theorem cut16_37023 : feasible 46 16 ⟨[15, 12, 7, 4, 3, 2, 1, 0], 37023, 1229979647, 12, 5⟩ = false := by decide
theorem cut16_4255 : feasible 46 16 ⟨[12, 7, 4, 3, 2, 1, 0], 4255, 17432575, 9, 3⟩ = false := by decide
theorem cut10_799 : feasible 52 10 ⟨[9, 8, 4, 3, 2, 1, 0], 799, 475135, 11, 4⟩ = false := by decide
theorem cut12_3359 : feasible 50 12 ⟨[11, 10, 8, 4, 3, 2, 1, 0], 3359, 8257535, 14, 5⟩ = false := by decide
theorem cut13_5407 : feasible 49 13 ⟨[12, 10, 8, 4, 3, 2, 1, 0], 5407, 22413311, 15, 4⟩ = false := by decide
theorem cut14_9503 : feasible 48 14 ⟨[13, 10, 8, 4, 3, 2, 1, 0], 9503, 79167487, 13, 4⟩ = false := by decide
theorem cut16_50463 : feasible 46 16 ⟨[15, 14, 10, 8, 4, 3, 2, 1, 0], 50463, 1944059903, 17, 5⟩ = false := by decide
theorem cut17_83231 : feasible 45 17 ⟨[16, 14, 10, 8, 4, 3, 2, 1, 0], 83231, 5727322111, 18, 4⟩ = false := by decide
theorem cut18_148767 : feasible 44 18 ⟨[17, 14, 10, 8, 4, 3, 2, 1, 0], 148767, 19788726271, 16, 4⟩ = false := by decide
theorem cut19_279839 : feasible 43 19 ⟨[18, 14, 10, 8, 4, 3, 2, 1, 0], 279839, 73375154175, 17, 3⟩ = false := by decide
theorem cut19_17695 : feasible 43 19 ⟨[14, 10, 8, 4, 3, 2, 1, 0], 17695, 290979839, 13, 3⟩ = false := by decide
theorem cut17_99615 : feasible 45 17 ⟨[16, 15, 10, 8, 4, 3, 2, 1, 0], 99615, 7644119039, 17, 5⟩ = false := by decide
theorem cut18_165151 : feasible 44 18 ⟨[17, 15, 10, 8, 4, 3, 2, 1, 0], 165151, 22728933375, 17, 6⟩ = false := by decide
theorem cut19_296223 : feasible 43 19 ⟨[18, 15, 10, 8, 4, 3, 2, 1, 0], 296223, 78769029119, 15, 4⟩ = false := by decide
theorem cut20_558367 : feasible 42 20 ⟨[19, 15, 10, 8, 4, 3, 2, 1, 0], 558367, 293852938239, 15, 5⟩ = false := by decide
theorem cut20_34079 : feasible 42 20 ⟨[15, 10, 8, 4, 3, 2, 1, 0], 34079, 1117782015, 12, 3⟩ = false := by decide
theorem cut13_6431 : feasible 49 13 ⟨[12, 11, 8, 4, 3, 2, 1, 0], 6431, 31064063, 14, 5⟩ = false := by decide
theorem cut14_10527 : feasible 48 14 ⟨[13, 11, 8, 4, 3, 2, 1, 0], 10527, 90963967, 13, 5⟩ = false := by decide
theorem cut16_51487 : feasible 46 16 ⟨[15, 14, 11, 8, 4, 3, 2, 1, 0], 51487, 1993342975, 18, 7⟩ = false := by decide
theorem cut17_84255 : feasible 45 17 ⟨[16, 14, 11, 8, 4, 3, 2, 1, 0], 84255, 5827985407, 17, 6⟩ = false := by decide
theorem cut17_18719 : feasible 45 17 ⟨[14, 11, 8, 4, 3, 2, 1, 0], 18719, 307232767, 13, 4⟩ = false := by decide

end Erdos28.PrefixCutoff
