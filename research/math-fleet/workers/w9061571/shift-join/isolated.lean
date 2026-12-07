prelude
import Init.Data.Nat.Gcd
import Init.Data.List.Lemmas
import Init.TacticsExtra
import Init.Omega
noncomputable def cop (y k : Nat) : Nat :=
  Nat.rec 0 (fun m ih => ih + (bif Nat.beq (Nat.gcd y m) 1 then 1 else 0)) k

def ys0 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
def shifts0 : List Nat := [1, 2, 6, 8, 20, 12, 42, 32, 54, 40, 110, 48, 156, 84, 120, 128]
private theorem shifts0_eq : ys0.map (fun y => y * cop y y) = shifts0 := by decide +kernel

def ys1 : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
def shifts1 : List Nat := [272, 108, 342, 160, 252, 220, 506, 192, 500, 312, 486, 336, 812, 240, 930, 512]
private theorem shifts1_eq : ys1.map (fun y => y * cop y y) = shifts1 := by decide +kernel

def ys2 : List Nat := [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]
def shifts2 : List Nat := [660, 544, 840, 432, 1332, 684, 936, 640, 1640, 504, 1806, 880, 1080, 1012, 2162, 768]
private theorem shifts2_eq : ys2.map (fun y => y * cop y y) = shifts2 := by decide +kernel

def ys3 : List Nat := [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]
def shifts3 : List Nat := [2058, 1000, 1632, 1248, 2756, 972, 2200, 1344, 2052, 1624, 3422, 960, 3660, 1860, 2268, 2048]
private theorem shifts3_eq : ys3.map (fun y => y * cop y y) = shifts3 := by decide +kernel

def ys4 : List Nat := [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]
def shifts4 : List Nat := [3120, 1320, 4422, 2176, 3036, 1680, 4970, 1728, 5256, 2664, 3000, 2736, 4620, 1872, 6162, 2560]
private theorem shifts4_eq : ys4.map (fun y => y * cop y y) = shifts4 := by decide +kernel

def ys5 : List Nat := [81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96]
def shifts5 : List Nat := [4374, 3280, 6806, 2016, 5440, 3612, 4872, 3520, 7832, 2160, 6552, 4048, 5580, 4324, 6840, 3072]
private theorem shifts5_eq : ys5.map (fun y => y * cop y y) = shifts5 := by decide +kernel

def ys6 : List Nat := [97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112]
def shifts6 : List Nat := [9312, 4116, 5940, 4000, 10100, 3264, 10506, 4992, 5040, 5512, 11342, 3888, 11772, 4400, 7992, 5376]
private theorem shifts6_eq : ys6.map (fun y => y * cop y y) = shifts6 := by decide +kernel

def ys7 : List Nat := [113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
def shifts7 : List Nat := [12656, 4104, 10120, 6496, 8424, 6844, 11424, 3840, 13310, 7320, 9840, 7440, 12500, 4536, 16002, 8192]
private theorem shifts7_eq : ys7.map (fun y => y * cop y y) = shifts7 := by decide +kernel

def ys8 : List Nat := [129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144]
def shifts8 : List Nat := [10836, 6240, 17030, 5280, 14364, 8844, 9720, 8704, 18632, 6072, 19182, 6720, 12972, 9940, 17160, 6912]
private theorem shifts8_eq : ys8.map (fun y => y * cop y y) = shifts8 := by decide +kernel

def ys9 : List Nat := [145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160]
def shifts9 : List Nat := [16240, 10512, 12348, 10656, 22052, 6000, 22650, 10944, 14688, 9240, 18600, 7488, 24492, 12324, 16536, 10240]
private theorem shifts9_eq : ys9.map (fun y => y * cop y y) = shifts9 := by decide +kernel

def ys10 : List Nat := [161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176]
def shifts10 : List Nat := [21252, 8748, 26406, 13120, 13200, 13612, 27722, 8064, 26364, 10880, 18468, 14448, 29756, 9744, 21000, 14080]
private theorem shifts10_eq : ys10.map (fun y => y * cop y y) = shifts10 := by decide +kernel

def ys11 : List Nat := [177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192]
def shifts11 : List Nat := [20532, 15664, 31862, 8640, 32580, 13104, 21960, 16192, 26640, 11160, 29920, 17296, 20412, 13680, 36290, 12288]
private theorem shifts11_eq : ys11.map (fun y => y * cop y y) = shifts11 := by decide +kernel

def ys12 : List Nat := [193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208]
def shifts12 : List Nat := [37056, 18624, 18720, 16464, 38612, 11880, 39402, 16000, 26532, 20200, 34104, 13056, 32800, 21012, 27324, 19968]
private theorem shifts12_eq : ys12.map (fun y => y * cop y y) = shifts12 := by decide +kernel

def ys13 : List Nat := [209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224]
def shifts13 : List Nat := [37620, 10080, 44310, 22048, 29820, 22684, 36120, 15552, 39060, 23544, 31536, 17600, 42432, 15984, 49506, 21504]
private theorem shifts13_eq : ys13.map (fun y => y * cop y y) = shifts13 := by decide +kernel

def ys14 : List Nat := [225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240]
def shifts14 : List Nat := [27000, 25312, 51302, 16416, 52212, 20240, 27720, 25984, 54056, 16848, 43240, 27376, 36972, 22848, 56882, 15360]
private theorem shifts14_eq : ys14.map (fun y => y * cop y y) = shifts14 := by decide +kernel

def ys15 : List Nat := [241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256]
def shifts15 : List Nat := [57840, 26620, 39366, 29280, 41160, 19680, 53352, 29760, 40836, 25000, 62750, 18144, 55660, 32004, 32640, 32768]
private theorem shifts15_eq : ys15.map (fun y => y * cop y y) = shifts15 := by decide +kernel

def ys16 : List Nat := [257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272]
def shifts16 : List Nat := [65792, 21672, 55944, 24960, 43848, 34060, 68906, 21120, 55120, 28728, 46992, 35376, 72092, 19440, 73170, 34816]
private theorem shifts16_eq : ys16.map (fun y => y * cop y y) = shifts16 := by decide +kernel

def ys17 : List Nat := [273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288]
def shifts17 : List Nat := [39312, 37264, 55000, 24288, 76452, 38364, 50220, 26880, 78680, 25944, 79806, 39760, 41040, 34320, 68880, 27648]
private theorem shifts17_eq : ys17.map (fun y => y * cop y y) = shifts17 := by decide +kernel

def ys18 : List Nat := [289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304]
def shifts18 : List Nat := [78608, 32480, 55872, 42048, 85556, 24696, 68440, 42624, 53460, 44104, 78936, 24000, 75852, 45300, 60600, 43776]
private theorem shifts18_eq : ys18.map (fun y => y * cop y y) = shifts18 := by decide +kernel

def ys19 : List Nat := [305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320]
def shifts19 : List Nat := [73200, 29376, 93942, 36960, 63036, 37200, 96410, 29952, 97656, 48984, 45360, 49296, 100172, 33072, 89320, 40960]
private theorem shifts19_eq : ys19.map (fun y => y * cop y y) = shifts19 := by decide +kernel

def ys20 : List Nat := [321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336]
def shifts20 : List Nat := [68052, 42504, 93024, 34992, 78000, 52812, 70632, 52480, 90804, 26400, 109230, 54448, 71928, 55444, 88440, 32256]
private theorem shifts20_eq : ys20.map (fun y => y * cop y y) = shifts20 := by decide +kernel

def ys21 : List Nat := [337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352]
def shifts21 : List Nat := [113232, 52728, 75936, 43520, 102300, 36936, 100842, 57792, 60720, 59512, 120062, 38976, 121452, 42000, 75816, 56320]
private theorem shifts21_eq : ys21.map (fun y => y * cop y y) = shifts21 := by decide +kernel

def ys22 : List Nat := [353, 354, 355, 356, 357, 358, 359, 360, 362, 363, 364, 366, 367, 368, 369, 371]
def shifts22 : List Nat := [124256, 41064, 99400, 62656, 68544, 63724, 128522, 34560, 65160, 79860, 52416, 43920, 134322, 64768, 88560, 115752]
private theorem shifts22_eq : ys22.map (fun y => y * cop y y) = shifts22 := by decide +kernel

def ys23 : List Nat := [372, 373, 374, 376, 377, 378, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389]
def shifts23 : List Nat := [44640, 138756, 59840, 69184, 126672, 40824, 54720, 96012, 72580, 146306, 49152, 92400, 74112, 97524, 74496, 150932]
private theorem shifts23_eq : ys23.map (fun y => y * cop y y) = shifts23 := by decide +kernel

def ys24 : List Nat := [390, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 406, 408]
def shifts24 : List Nat := [37440, 65856, 102180, 77224, 123240, 47520, 157212, 78804, 86184, 64000, 160400, 53064, 145080, 80800, 68208, 52224]
private theorem shifts24_eq : ys24.map (fun y => y * cop y y) = shifts24 := by decide +kernel

def ys25 : List Nat := [409, 410, 412, 413, 414, 416, 417, 418, 419, 420, 421, 423, 424, 425, 428, 429]
def shifts25 : List Nat := [166872, 65600, 84048, 143724, 54648, 79872, 115092, 75240, 175142, 40320, 176820, 116748, 88192, 136000, 90736, 102960]
private theorem shifts25_eq : ys25.map (fun y => y * cop y y) = shifts25 := by decide +kernel

def ys26 : List Nat := [432, 436, 438, 439, 441, 442, 443, 444, 445, 446, 448, 451, 452, 453, 454, 456]
def shifts26 : List Nat := [62208, 94176, 63072, 192282, 111132, 84864, 195806, 63936, 156640, 99012, 86016, 180400, 101248, 135900, 102604, 65664]
private theorem shifts26_eq : ys26.map (fun y => y * cop y y) = shifts26 := by decide +kernel

def ys27 : List Nat := [457, 458, 459, 460, 461, 463, 464, 465, 466, 467, 468, 469, 470, 472, 474, 476]
def shifts27 : List Nat := [208392, 104424, 132192, 80960, 212060, 213906, 103936, 111600, 108112, 217622, 67392, 185724, 86480, 109504, 73944, 91392]
private theorem shifts27_eq : ys27.map (fun y => y * cop y y) = shifts27 := by decide +kernel

def ys28 : List Nat := [477, 478, 479, 480, 481, 483, 484, 488, 489, 490, 491, 492, 493, 494, 498, 500]
def shifts28 : List Nat := [148824, 113764, 228962, 61440, 207792, 127512, 106480, 117120, 158436, 82320, 240590, 78720, 220864, 106704, 81672, 100000]
private theorem shifts28_eq : ys28.map (fun y => y * cop y y) = shifts28 := by decide +kernel

def ys29 : List Nat := [501, 503, 506, 507, 512, 514, 515, 522, 523, 528, 529, 531, 538, 541, 544, 546]
def shifts29 : List Nat := [166332, 252506, 111320, 158184, 131072, 131584, 210120, 87696, 273006, 84480, 267674, 184788, 144184, 292140, 139264, 78624]
private theorem shifts29_eq : ys29.map (fun y => y * cop y y) = shifts29 := by decide +kernel

def ys30 : List Nat := [547, 549, 551, 552, 554, 559, 560, 561, 563, 564, 565, 568, 571, 576, 581, 582]
def shifts30 : List Nat := [298662, 197640, 277704, 97152, 152904, 281736, 107520, 179520, 316406, 103776, 253120, 159040, 325470, 110592, 285852, 111744]
private theorem shifts30_eq : ys30.map (fun y => y * cop y y) = shifts30 := by decide +kernel

def ys31 : List Nat := [583, 589, 593, 608, 619, 623, 627, 628, 634, 686, 688, 706, 756, 827]
def shifts31 : List Nat := [303160, 318060, 351056, 175104, 382542, 328944, 225720, 195936, 200344, 201684, 231168, 248512, 163296, 683102]
private theorem shifts31_eq : ys31.map (fun y => y * cop y y) = shifts31 := by decide +kernel

def YS : List Nat := ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25 ++ ys26 ++ ys27 ++ ys28 ++ ys29 ++ ys30 ++ ys31
def SHIFTS : List Nat := shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 ++ shifts26 ++ shifts27 ++ shifts28 ++ shifts29 ++ shifts30 ++ shifts31
private theorem YS_pos : ∀ y ∈ YS, 0 < y := by decide +kernel
private theorem join_shift_blocks (xs ys xs' ys' : List Nat)
    (hx : xs.map (fun y : Nat => y * cop y y) = xs')
    (hy : ys.map (fun y : Nat => y * cop y y) = ys') :
    (xs ++ ys).map (fun y : Nat => y * cop y y) = xs' ++ ys' := by
  rw [List.map_append, hx, hy]

private theorem joined_shifts_1 :
    (ys0 ++ ys1).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 :=
  join_shift_blocks (ys0) ys1 (shifts0) shifts1 shifts0_eq shifts1_eq

private theorem joined_shifts_2 :
    (ys0 ++ ys1 ++ ys2).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 :=
  join_shift_blocks (ys0 ++ ys1) ys2 (shifts0 ++ shifts1) shifts2 joined_shifts_1 shifts2_eq

private theorem joined_shifts_3 :
    (ys0 ++ ys1 ++ ys2 ++ ys3).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2) ys3 (shifts0 ++ shifts1 ++ shifts2) shifts3 joined_shifts_2 shifts3_eq

private theorem joined_shifts_4 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3) ys4 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3) shifts4 joined_shifts_3 shifts4_eq

private theorem joined_shifts_5 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4) ys5 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4) shifts5 joined_shifts_4 shifts5_eq

private theorem joined_shifts_6 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5) ys6 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5) shifts6 joined_shifts_5 shifts6_eq

private theorem joined_shifts_7 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6) ys7 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6) shifts7 joined_shifts_6 shifts7_eq

private theorem joined_shifts_8 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7) ys8 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7) shifts8 joined_shifts_7 shifts8_eq

private theorem joined_shifts_9 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8) ys9 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8) shifts9 joined_shifts_8 shifts9_eq

private theorem joined_shifts_10 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9) ys10 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9) shifts10 joined_shifts_9 shifts10_eq

private theorem joined_shifts_11 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10) ys11 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10) shifts11 joined_shifts_10 shifts11_eq

private theorem joined_shifts_12 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11) ys12 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11) shifts12 joined_shifts_11 shifts12_eq

private theorem joined_shifts_13 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12) ys13 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12) shifts13 joined_shifts_12 shifts13_eq

private theorem joined_shifts_14 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13) ys14 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13) shifts14 joined_shifts_13 shifts14_eq

private theorem joined_shifts_15 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14) ys15 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14) shifts15 joined_shifts_14 shifts15_eq

private theorem joined_shifts_16 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15) ys16 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15) shifts16 joined_shifts_15 shifts16_eq

private theorem joined_shifts_17 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16) ys17 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16) shifts17 joined_shifts_16 shifts17_eq

private theorem joined_shifts_18 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17) ys18 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17) shifts18 joined_shifts_17 shifts18_eq

private theorem joined_shifts_19 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18) ys19 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18) shifts19 joined_shifts_18 shifts19_eq

private theorem joined_shifts_20 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19) ys20 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19) shifts20 joined_shifts_19 shifts20_eq

private theorem joined_shifts_21 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20) ys21 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20) shifts21 joined_shifts_20 shifts21_eq

private theorem joined_shifts_22 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21) ys22 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21) shifts22 joined_shifts_21 shifts22_eq

private theorem joined_shifts_23 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22) ys23 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22) shifts23 joined_shifts_22 shifts23_eq

private theorem joined_shifts_24 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23) ys24 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23) shifts24 joined_shifts_23 shifts24_eq

private theorem joined_shifts_25 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24) ys25 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24) shifts25 joined_shifts_24 shifts25_eq

private theorem joined_shifts_26 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25 ++ ys26).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 ++ shifts26 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25) ys26 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25) shifts26 joined_shifts_25 shifts26_eq

private theorem joined_shifts_27 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25 ++ ys26 ++ ys27).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 ++ shifts26 ++ shifts27 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25 ++ ys26) ys27 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 ++ shifts26) shifts27 joined_shifts_26 shifts27_eq

private theorem joined_shifts_28 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25 ++ ys26 ++ ys27 ++ ys28).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 ++ shifts26 ++ shifts27 ++ shifts28 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25 ++ ys26 ++ ys27) ys28 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 ++ shifts26 ++ shifts27) shifts28 joined_shifts_27 shifts28_eq

private theorem joined_shifts_29 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25 ++ ys26 ++ ys27 ++ ys28 ++ ys29).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 ++ shifts26 ++ shifts27 ++ shifts28 ++ shifts29 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25 ++ ys26 ++ ys27 ++ ys28) ys29 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 ++ shifts26 ++ shifts27 ++ shifts28) shifts29 joined_shifts_28 shifts29_eq

private theorem joined_shifts_30 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25 ++ ys26 ++ ys27 ++ ys28 ++ ys29 ++ ys30).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 ++ shifts26 ++ shifts27 ++ shifts28 ++ shifts29 ++ shifts30 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25 ++ ys26 ++ ys27 ++ ys28 ++ ys29) ys30 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 ++ shifts26 ++ shifts27 ++ shifts28 ++ shifts29) shifts30 joined_shifts_29 shifts30_eq

private theorem joined_shifts_31 :
    (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25 ++ ys26 ++ ys27 ++ ys28 ++ ys29 ++ ys30 ++ ys31).map (fun y : Nat => y * cop y y) =
      shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 ++ shifts26 ++ shifts27 ++ shifts28 ++ shifts29 ++ shifts30 ++ shifts31 :=
  join_shift_blocks (ys0 ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13 ++ ys14 ++ ys15 ++ ys16 ++ ys17 ++ ys18 ++ ys19 ++ ys20 ++ ys21 ++ ys22 ++ ys23 ++ ys24 ++ ys25 ++ ys26 ++ ys27 ++ ys28 ++ ys29 ++ ys30) ys31 (shifts0 ++ shifts1 ++ shifts2 ++ shifts3 ++ shifts4 ++ shifts5 ++ shifts6 ++ shifts7 ++ shifts8 ++ shifts9 ++ shifts10 ++ shifts11 ++ shifts12 ++ shifts13 ++ shifts14 ++ shifts15 ++ shifts16 ++ shifts17 ++ shifts18 ++ shifts19 ++ shifts20 ++ shifts21 ++ shifts22 ++ shifts23 ++ shifts24 ++ shifts25 ++ shifts26 ++ shifts27 ++ shifts28 ++ shifts29 ++ shifts30) shifts31 joined_shifts_30 shifts31_eq

private theorem SHIFTS_eq : YS.map (fun y : Nat => y * cop y y) = SHIFTS :=
  joined_shifts_31


#print axioms SHIFTS_eq
