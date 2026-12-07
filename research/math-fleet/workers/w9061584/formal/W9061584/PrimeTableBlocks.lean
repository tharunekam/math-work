import W9061584.PrimeTableData

namespace W9061584.Search
set_option maxRecDepth 16384

private theorem prime0 : tableRange entryOK 0 16 = true := by decide +kernel
private theorem prime1 : tableRange entryOK 16 16 = true := by decide +kernel
private theorem prime2 : tableRange entryOK 32 16 = true := by decide +kernel
private theorem prime3 : tableRange entryOK 48 16 = true := by decide +kernel
private theorem prime4 : tableRange entryOK 64 16 = true := by decide +kernel
private theorem prime5 : tableRange entryOK 80 16 = true := by decide +kernel
private theorem prime6 : tableRange entryOK 96 16 = true := by decide +kernel
private theorem prime7 : tableRange entryOK 112 16 = true := by decide +kernel
private theorem prime8 : tableRange entryOK 128 16 = true := by decide +kernel
private theorem prime9 : tableRange entryOK 144 16 = true := by decide +kernel
private theorem prime10 : tableRange entryOK 160 16 = true := by decide +kernel
private theorem prime11 : tableRange entryOK 176 16 = true := by decide +kernel
private theorem prime12 : tableRange entryOK 192 16 = true := by decide +kernel
private theorem prime13 : tableRange entryOK 208 16 = true := by decide +kernel
private theorem prime14 : tableRange entryOK 224 16 = true := by decide +kernel
private theorem prime15 : tableRange entryOK 240 16 = true := by decide +kernel
private theorem prime16 : tableRange entryOK 256 16 = true := by decide +kernel
private theorem prime17 : tableRange entryOK 272 16 = true := by decide +kernel
private theorem prime18 : tableRange entryOK 288 16 = true := by decide +kernel
private theorem prime19 : tableRange entryOK 304 16 = true := by decide +kernel
private theorem prime20 : tableRange entryOK 320 16 = true := by decide +kernel
private theorem prime21 : tableRange entryOK 336 16 = true := by decide +kernel
private theorem prime22 : tableRange entryOK 352 16 = true := by decide +kernel
private theorem prime23 : tableRange entryOK 368 16 = true := by decide +kernel
private theorem prime24 : tableRange entryOK 384 16 = true := by decide +kernel
private theorem prime25 : tableRange entryOK 400 16 = true := by decide +kernel
private theorem prime26 : tableRange entryOK 416 16 = true := by decide +kernel
private theorem prime27 : tableRange entryOK 432 16 = true := by decide +kernel
private theorem prime28 : tableRange entryOK 448 16 = true := by decide +kernel
private theorem prime29 : tableRange entryOK 464 16 = true := by decide +kernel
private theorem prime30 : tableRange entryOK 480 16 = true := by decide +kernel
private theorem prime31 : tableRange entryOK 496 16 = true := by decide +kernel
private theorem prime32 : tableRange entryOK 512 16 = true := by decide +kernel
private theorem prime33 : tableRange entryOK 528 16 = true := by decide +kernel
private theorem prime34 : tableRange entryOK 544 16 = true := by decide +kernel
private theorem prime35 : tableRange entryOK 560 16 = true := by decide +kernel
private theorem prime36 : tableRange entryOK 576 16 = true := by decide +kernel
private theorem prime37 : tableRange entryOK 592 16 = true := by decide +kernel
private theorem prime38 : tableRange entryOK 608 16 = true := by decide +kernel
private theorem prime39 : tableRange entryOK 624 16 = true := by decide +kernel
private theorem prime40 : tableRange entryOK 640 16 = true := by decide +kernel
private theorem prime41 : tableRange entryOK 656 16 = true := by decide +kernel
private theorem prime42 : tableRange entryOK 672 16 = true := by decide +kernel
private theorem prime43 : tableRange entryOK 688 16 = true := by decide +kernel
private theorem prime44 : tableRange entryOK 704 16 = true := by decide +kernel
private theorem prime45 : tableRange entryOK 720 16 = true := by decide +kernel
private theorem prime46 : tableRange entryOK 736 16 = true := by decide +kernel
private theorem prime47 : tableRange entryOK 752 16 = true := by decide +kernel
private theorem prime48 : tableRange entryOK 768 16 = true := by decide +kernel
private theorem prime49 : tableRange entryOK 784 16 = true := by decide +kernel
private theorem prime50 : tableRange entryOK 800 16 = true := by decide +kernel
private theorem prime51 : tableRange entryOK 816 16 = true := by decide +kernel
private theorem prime52 : tableRange entryOK 832 16 = true := by decide +kernel
private theorem prime53 : tableRange entryOK 848 16 = true := by decide +kernel
private theorem prime54 : tableRange entryOK 864 16 = true := by decide +kernel
private theorem prime55 : tableRange entryOK 880 16 = true := by decide +kernel
private theorem prime56 : tableRange entryOK 896 16 = true := by decide +kernel

private theorem prime_blocks : ∀ j, j < 57 → tableRange entryOK (j*16) 16 = true
  | 0, _ => prime0
  | 1, _ => prime1
  | 2, _ => prime2
  | 3, _ => prime3
  | 4, _ => prime4
  | 5, _ => prime5
  | 6, _ => prime6
  | 7, _ => prime7
  | 8, _ => prime8
  | 9, _ => prime9
  | 10, _ => prime10
  | 11, _ => prime11
  | 12, _ => prime12
  | 13, _ => prime13
  | 14, _ => prime14
  | 15, _ => prime15
  | 16, _ => prime16
  | 17, _ => prime17
  | 18, _ => prime18
  | 19, _ => prime19
  | 20, _ => prime20
  | 21, _ => prime21
  | 22, _ => prime22
  | 23, _ => prime23
  | 24, _ => prime24
  | 25, _ => prime25
  | 26, _ => prime26
  | 27, _ => prime27
  | 28, _ => prime28
  | 29, _ => prime29
  | 30, _ => prime30
  | 31, _ => prime31
  | 32, _ => prime32
  | 33, _ => prime33
  | 34, _ => prime34
  | 35, _ => prime35
  | 36, _ => prime36
  | 37, _ => prime37
  | 38, _ => prime38
  | 39, _ => prime39
  | 40, _ => prime40
  | 41, _ => prime41
  | 42, _ => prime42
  | 43, _ => prime43
  | 44, _ => prime44
  | 45, _ => prime45
  | 46, _ => prime46
  | 47, _ => prime47
  | 48, _ => prime48
  | 49, _ => prime49
  | 50, _ => prime50
  | 51, _ => prime51
  | 52, _ => prime52
  | 53, _ => prime53
  | 54, _ => prime54
  | 55, _ => prime55
  | 56, _ => prime56
  | j+57, h => by omega

theorem prime_valid {i : ℕ} (hi : i ≤ 900) : entryOK i = true := by
  have h := prime_blocks (i/16) (by omega)
  have hm := tableRange_hit (j := i%16) h (Nat.mod_lt _ (by decide))
  have he : i/16*16+i%16 = i := by omega
  simpa only [he] using hm

private theorem cover0 : tableRange lookupOK 0 32 = true := by decide +kernel
private theorem cover1 : tableRange lookupOK 32 32 = true := by decide +kernel
private theorem cover2 : tableRange lookupOK 64 32 = true := by decide +kernel
private theorem cover3 : tableRange lookupOK 96 32 = true := by decide +kernel
private theorem cover4 : tableRange lookupOK 128 32 = true := by decide +kernel
private theorem cover5 : tableRange lookupOK 160 32 = true := by decide +kernel
private theorem cover6 : tableRange lookupOK 192 32 = true := by decide +kernel
private theorem cover7 : tableRange lookupOK 224 32 = true := by decide +kernel
private theorem cover8 : tableRange lookupOK 256 32 = true := by decide +kernel
private theorem cover9 : tableRange lookupOK 288 32 = true := by decide +kernel
private theorem cover10 : tableRange lookupOK 320 32 = true := by decide +kernel
private theorem cover11 : tableRange lookupOK 352 32 = true := by decide +kernel
private theorem cover12 : tableRange lookupOK 384 32 = true := by decide +kernel
private theorem cover13 : tableRange lookupOK 416 32 = true := by decide +kernel
private theorem cover14 : tableRange lookupOK 448 32 = true := by decide +kernel
private theorem cover15 : tableRange lookupOK 480 32 = true := by decide +kernel
private theorem cover16 : tableRange lookupOK 512 32 = true := by decide +kernel
private theorem cover17 : tableRange lookupOK 544 32 = true := by decide +kernel
private theorem cover18 : tableRange lookupOK 576 32 = true := by decide +kernel
private theorem cover19 : tableRange lookupOK 608 32 = true := by decide +kernel
private theorem cover20 : tableRange lookupOK 640 32 = true := by decide +kernel
private theorem cover21 : tableRange lookupOK 672 32 = true := by decide +kernel
private theorem cover22 : tableRange lookupOK 704 32 = true := by decide +kernel
private theorem cover23 : tableRange lookupOK 736 32 = true := by decide +kernel
private theorem cover24 : tableRange lookupOK 768 32 = true := by decide +kernel
private theorem cover25 : tableRange lookupOK 800 32 = true := by decide +kernel
private theorem cover26 : tableRange lookupOK 832 32 = true := by decide +kernel
private theorem cover27 : tableRange lookupOK 864 32 = true := by decide +kernel
private theorem cover28 : tableRange lookupOK 896 32 = true := by decide +kernel
private theorem cover29 : tableRange lookupOK 928 32 = true := by decide +kernel
private theorem cover30 : tableRange lookupOK 960 32 = true := by decide +kernel
private theorem cover31 : tableRange lookupOK 992 32 = true := by decide +kernel
private theorem cover32 : tableRange lookupOK 1024 32 = true := by decide +kernel
private theorem cover33 : tableRange lookupOK 1056 32 = true := by decide +kernel
private theorem cover34 : tableRange lookupOK 1088 32 = true := by decide +kernel
private theorem cover35 : tableRange lookupOK 1120 32 = true := by decide +kernel
private theorem cover36 : tableRange lookupOK 1152 32 = true := by decide +kernel
private theorem cover37 : tableRange lookupOK 1184 32 = true := by decide +kernel
private theorem cover38 : tableRange lookupOK 1216 32 = true := by decide +kernel
private theorem cover39 : tableRange lookupOK 1248 32 = true := by decide +kernel
private theorem cover40 : tableRange lookupOK 1280 32 = true := by decide +kernel
private theorem cover41 : tableRange lookupOK 1312 32 = true := by decide +kernel
private theorem cover42 : tableRange lookupOK 1344 32 = true := by decide +kernel
private theorem cover43 : tableRange lookupOK 1376 32 = true := by decide +kernel
private theorem cover44 : tableRange lookupOK 1408 32 = true := by decide +kernel
private theorem cover45 : tableRange lookupOK 1440 32 = true := by decide +kernel
private theorem cover46 : tableRange lookupOK 1472 32 = true := by decide +kernel
private theorem cover47 : tableRange lookupOK 1504 32 = true := by decide +kernel
private theorem cover48 : tableRange lookupOK 1536 32 = true := by decide +kernel
private theorem cover49 : tableRange lookupOK 1568 32 = true := by decide +kernel
private theorem cover50 : tableRange lookupOK 1600 32 = true := by decide +kernel
private theorem cover51 : tableRange lookupOK 1632 32 = true := by decide +kernel
private theorem cover52 : tableRange lookupOK 1664 32 = true := by decide +kernel
private theorem cover53 : tableRange lookupOK 1696 32 = true := by decide +kernel
private theorem cover54 : tableRange lookupOK 1728 32 = true := by decide +kernel
private theorem cover55 : tableRange lookupOK 1760 32 = true := by decide +kernel
private theorem cover56 : tableRange lookupOK 1792 32 = true := by decide +kernel
private theorem cover57 : tableRange lookupOK 1824 32 = true := by decide +kernel
private theorem cover58 : tableRange lookupOK 1856 32 = true := by decide +kernel
private theorem cover59 : tableRange lookupOK 1888 32 = true := by decide +kernel
private theorem cover60 : tableRange lookupOK 1920 32 = true := by decide +kernel
private theorem cover61 : tableRange lookupOK 1952 32 = true := by decide +kernel
private theorem cover62 : tableRange lookupOK 1984 32 = true := by decide +kernel
private theorem cover63 : tableRange lookupOK 2016 32 = true := by decide +kernel
private theorem cover64 : tableRange lookupOK 2048 32 = true := by decide +kernel
private theorem cover65 : tableRange lookupOK 2080 32 = true := by decide +kernel
private theorem cover66 : tableRange lookupOK 2112 32 = true := by decide +kernel
private theorem cover67 : tableRange lookupOK 2144 32 = true := by decide +kernel
private theorem cover68 : tableRange lookupOK 2176 32 = true := by decide +kernel
private theorem cover69 : tableRange lookupOK 2208 32 = true := by decide +kernel
private theorem cover70 : tableRange lookupOK 2240 32 = true := by decide +kernel
private theorem cover71 : tableRange lookupOK 2272 32 = true := by decide +kernel
private theorem cover72 : tableRange lookupOK 2304 32 = true := by decide +kernel
private theorem cover73 : tableRange lookupOK 2336 32 = true := by decide +kernel
private theorem cover74 : tableRange lookupOK 2368 32 = true := by decide +kernel
private theorem cover75 : tableRange lookupOK 2400 32 = true := by decide +kernel
private theorem cover76 : tableRange lookupOK 2432 32 = true := by decide +kernel
private theorem cover77 : tableRange lookupOK 2464 32 = true := by decide +kernel
private theorem cover78 : tableRange lookupOK 2496 32 = true := by decide +kernel
private theorem cover79 : tableRange lookupOK 2528 32 = true := by decide +kernel
private theorem cover80 : tableRange lookupOK 2560 32 = true := by decide +kernel
private theorem cover81 : tableRange lookupOK 2592 32 = true := by decide +kernel
private theorem cover82 : tableRange lookupOK 2624 32 = true := by decide +kernel
private theorem cover83 : tableRange lookupOK 2656 32 = true := by decide +kernel
private theorem cover84 : tableRange lookupOK 2688 32 = true := by decide +kernel
private theorem cover85 : tableRange lookupOK 2720 32 = true := by decide +kernel
private theorem cover86 : tableRange lookupOK 2752 32 = true := by decide +kernel
private theorem cover87 : tableRange lookupOK 2784 32 = true := by decide +kernel
private theorem cover88 : tableRange lookupOK 2816 32 = true := by decide +kernel
private theorem cover89 : tableRange lookupOK 2848 32 = true := by decide +kernel
private theorem cover90 : tableRange lookupOK 2880 32 = true := by decide +kernel
private theorem cover91 : tableRange lookupOK 2912 32 = true := by decide +kernel
private theorem cover92 : tableRange lookupOK 2944 32 = true := by decide +kernel
private theorem cover93 : tableRange lookupOK 2976 32 = true := by decide +kernel
private theorem cover94 : tableRange lookupOK 3008 32 = true := by decide +kernel
private theorem cover95 : tableRange lookupOK 3040 32 = true := by decide +kernel
private theorem cover96 : tableRange lookupOK 3072 32 = true := by decide +kernel
private theorem cover97 : tableRange lookupOK 3104 32 = true := by decide +kernel
private theorem cover98 : tableRange lookupOK 3136 32 = true := by decide +kernel
private theorem cover99 : tableRange lookupOK 3168 32 = true := by decide +kernel
private theorem cover100 : tableRange lookupOK 3200 32 = true := by decide +kernel
private theorem cover101 : tableRange lookupOK 3232 32 = true := by decide +kernel
private theorem cover102 : tableRange lookupOK 3264 32 = true := by decide +kernel
private theorem cover103 : tableRange lookupOK 3296 32 = true := by decide +kernel
private theorem cover104 : tableRange lookupOK 3328 32 = true := by decide +kernel
private theorem cover105 : tableRange lookupOK 3360 32 = true := by decide +kernel
private theorem cover106 : tableRange lookupOK 3392 32 = true := by decide +kernel
private theorem cover107 : tableRange lookupOK 3424 32 = true := by decide +kernel
private theorem cover108 : tableRange lookupOK 3456 32 = true := by decide +kernel
private theorem cover109 : tableRange lookupOK 3488 32 = true := by decide +kernel
private theorem cover110 : tableRange lookupOK 3520 32 = true := by decide +kernel
private theorem cover111 : tableRange lookupOK 3552 32 = true := by decide +kernel
private theorem cover112 : tableRange lookupOK 3584 32 = true := by decide +kernel
private theorem cover113 : tableRange lookupOK 3616 32 = true := by decide +kernel
private theorem cover114 : tableRange lookupOK 3648 32 = true := by decide +kernel
private theorem cover115 : tableRange lookupOK 3680 32 = true := by decide +kernel
private theorem cover116 : tableRange lookupOK 3712 32 = true := by decide +kernel
private theorem cover117 : tableRange lookupOK 3744 32 = true := by decide +kernel
private theorem cover118 : tableRange lookupOK 3776 32 = true := by decide +kernel
private theorem cover119 : tableRange lookupOK 3808 32 = true := by decide +kernel
private theorem cover120 : tableRange lookupOK 3840 32 = true := by decide +kernel
private theorem cover121 : tableRange lookupOK 3872 32 = true := by decide +kernel
private theorem cover122 : tableRange lookupOK 3904 32 = true := by decide +kernel
private theorem cover123 : tableRange lookupOK 3936 32 = true := by decide +kernel
private theorem cover124 : tableRange lookupOK 3968 32 = true := by decide +kernel
private theorem cover125 : tableRange lookupOK 4000 32 = true := by decide +kernel
private theorem cover126 : tableRange lookupOK 4032 32 = true := by decide +kernel
private theorem cover127 : tableRange lookupOK 4064 32 = true := by decide +kernel
private theorem cover128 : tableRange lookupOK 4096 32 = true := by decide +kernel
private theorem cover129 : tableRange lookupOK 4128 32 = true := by decide +kernel
private theorem cover130 : tableRange lookupOK 4160 32 = true := by decide +kernel
private theorem cover131 : tableRange lookupOK 4192 32 = true := by decide +kernel
private theorem cover132 : tableRange lookupOK 4224 32 = true := by decide +kernel
private theorem cover133 : tableRange lookupOK 4256 32 = true := by decide +kernel
private theorem cover134 : tableRange lookupOK 4288 32 = true := by decide +kernel
private theorem cover135 : tableRange lookupOK 4320 32 = true := by decide +kernel
private theorem cover136 : tableRange lookupOK 4352 32 = true := by decide +kernel
private theorem cover137 : tableRange lookupOK 4384 32 = true := by decide +kernel
private theorem cover138 : tableRange lookupOK 4416 32 = true := by decide +kernel
private theorem cover139 : tableRange lookupOK 4448 32 = true := by decide +kernel
private theorem cover140 : tableRange lookupOK 4480 32 = true := by decide +kernel
private theorem cover141 : tableRange lookupOK 4512 32 = true := by decide +kernel
private theorem cover142 : tableRange lookupOK 4544 32 = true := by decide +kernel
private theorem cover143 : tableRange lookupOK 4576 32 = true := by decide +kernel
private theorem cover144 : tableRange lookupOK 4608 32 = true := by decide +kernel
private theorem cover145 : tableRange lookupOK 4640 32 = true := by decide +kernel
private theorem cover146 : tableRange lookupOK 4672 32 = true := by decide +kernel
private theorem cover147 : tableRange lookupOK 4704 32 = true := by decide +kernel
private theorem cover148 : tableRange lookupOK 4736 32 = true := by decide +kernel
private theorem cover149 : tableRange lookupOK 4768 32 = true := by decide +kernel
private theorem cover150 : tableRange lookupOK 4800 32 = true := by decide +kernel
private theorem cover151 : tableRange lookupOK 4832 32 = true := by decide +kernel
private theorem cover152 : tableRange lookupOK 4864 32 = true := by decide +kernel
private theorem cover153 : tableRange lookupOK 4896 32 = true := by decide +kernel
private theorem cover154 : tableRange lookupOK 4928 32 = true := by decide +kernel
private theorem cover155 : tableRange lookupOK 4960 32 = true := by decide +kernel
private theorem cover156 : tableRange lookupOK 4992 32 = true := by decide +kernel
private theorem cover157 : tableRange lookupOK 5024 32 = true := by decide +kernel
private theorem cover158 : tableRange lookupOK 5056 32 = true := by decide +kernel
private theorem cover159 : tableRange lookupOK 5088 32 = true := by decide +kernel
private theorem cover160 : tableRange lookupOK 5120 32 = true := by decide +kernel
private theorem cover161 : tableRange lookupOK 5152 32 = true := by decide +kernel
private theorem cover162 : tableRange lookupOK 5184 32 = true := by decide +kernel
private theorem cover163 : tableRange lookupOK 5216 32 = true := by decide +kernel
private theorem cover164 : tableRange lookupOK 5248 32 = true := by decide +kernel
private theorem cover165 : tableRange lookupOK 5280 32 = true := by decide +kernel
private theorem cover166 : tableRange lookupOK 5312 32 = true := by decide +kernel
private theorem cover167 : tableRange lookupOK 5344 32 = true := by decide +kernel
private theorem cover168 : tableRange lookupOK 5376 32 = true := by decide +kernel
private theorem cover169 : tableRange lookupOK 5408 32 = true := by decide +kernel
private theorem cover170 : tableRange lookupOK 5440 32 = true := by decide +kernel
private theorem cover171 : tableRange lookupOK 5472 32 = true := by decide +kernel
private theorem cover172 : tableRange lookupOK 5504 32 = true := by decide +kernel
private theorem cover173 : tableRange lookupOK 5536 32 = true := by decide +kernel
private theorem cover174 : tableRange lookupOK 5568 32 = true := by decide +kernel
private theorem cover175 : tableRange lookupOK 5600 32 = true := by decide +kernel
private theorem cover176 : tableRange lookupOK 5632 32 = true := by decide +kernel
private theorem cover177 : tableRange lookupOK 5664 32 = true := by decide +kernel
private theorem cover178 : tableRange lookupOK 5696 32 = true := by decide +kernel
private theorem cover179 : tableRange lookupOK 5728 32 = true := by decide +kernel
private theorem cover180 : tableRange lookupOK 5760 32 = true := by decide +kernel
private theorem cover181 : tableRange lookupOK 5792 32 = true := by decide +kernel
private theorem cover182 : tableRange lookupOK 5824 32 = true := by decide +kernel
private theorem cover183 : tableRange lookupOK 5856 32 = true := by decide +kernel
private theorem cover184 : tableRange lookupOK 5888 32 = true := by decide +kernel
private theorem cover185 : tableRange lookupOK 5920 32 = true := by decide +kernel
private theorem cover186 : tableRange lookupOK 5952 32 = true := by decide +kernel
private theorem cover187 : tableRange lookupOK 5984 32 = true := by decide +kernel
private theorem cover188 : tableRange lookupOK 6016 32 = true := by decide +kernel
private theorem cover189 : tableRange lookupOK 6048 32 = true := by decide +kernel
private theorem cover190 : tableRange lookupOK 6080 32 = true := by decide +kernel
private theorem cover191 : tableRange lookupOK 6112 32 = true := by decide +kernel
private theorem cover192 : tableRange lookupOK 6144 32 = true := by decide +kernel
private theorem cover193 : tableRange lookupOK 6176 32 = true := by decide +kernel
private theorem cover194 : tableRange lookupOK 6208 32 = true := by decide +kernel
private theorem cover195 : tableRange lookupOK 6240 32 = true := by decide +kernel
private theorem cover196 : tableRange lookupOK 6272 32 = true := by decide +kernel
private theorem cover197 : tableRange lookupOK 6304 32 = true := by decide +kernel
private theorem cover198 : tableRange lookupOK 6336 32 = true := by decide +kernel
private theorem cover199 : tableRange lookupOK 6368 32 = true := by decide +kernel
private theorem cover200 : tableRange lookupOK 6400 32 = true := by decide +kernel
private theorem cover201 : tableRange lookupOK 6432 32 = true := by decide +kernel
private theorem cover202 : tableRange lookupOK 6464 32 = true := by decide +kernel
private theorem cover203 : tableRange lookupOK 6496 32 = true := by decide +kernel
private theorem cover204 : tableRange lookupOK 6528 32 = true := by decide +kernel
private theorem cover205 : tableRange lookupOK 6560 32 = true := by decide +kernel
private theorem cover206 : tableRange lookupOK 6592 32 = true := by decide +kernel
private theorem cover207 : tableRange lookupOK 6624 32 = true := by decide +kernel
private theorem cover208 : tableRange lookupOK 6656 32 = true := by decide +kernel
private theorem cover209 : tableRange lookupOK 6688 32 = true := by decide +kernel
private theorem cover210 : tableRange lookupOK 6720 32 = true := by decide +kernel
private theorem cover211 : tableRange lookupOK 6752 32 = true := by decide +kernel
private theorem cover212 : tableRange lookupOK 6784 32 = true := by decide +kernel
private theorem cover213 : tableRange lookupOK 6816 32 = true := by decide +kernel
private theorem cover214 : tableRange lookupOK 6848 32 = true := by decide +kernel
private theorem cover215 : tableRange lookupOK 6880 32 = true := by decide +kernel
private theorem cover216 : tableRange lookupOK 6912 32 = true := by decide +kernel
private theorem cover217 : tableRange lookupOK 6944 32 = true := by decide +kernel
private theorem cover218 : tableRange lookupOK 6976 32 = true := by decide +kernel

private theorem cover_blocks : ∀ j, j < 219 → tableRange lookupOK (j*32) 32 = true
  | 0, _ => cover0
  | 1, _ => cover1
  | 2, _ => cover2
  | 3, _ => cover3
  | 4, _ => cover4
  | 5, _ => cover5
  | 6, _ => cover6
  | 7, _ => cover7
  | 8, _ => cover8
  | 9, _ => cover9
  | 10, _ => cover10
  | 11, _ => cover11
  | 12, _ => cover12
  | 13, _ => cover13
  | 14, _ => cover14
  | 15, _ => cover15
  | 16, _ => cover16
  | 17, _ => cover17
  | 18, _ => cover18
  | 19, _ => cover19
  | 20, _ => cover20
  | 21, _ => cover21
  | 22, _ => cover22
  | 23, _ => cover23
  | 24, _ => cover24
  | 25, _ => cover25
  | 26, _ => cover26
  | 27, _ => cover27
  | 28, _ => cover28
  | 29, _ => cover29
  | 30, _ => cover30
  | 31, _ => cover31
  | 32, _ => cover32
  | 33, _ => cover33
  | 34, _ => cover34
  | 35, _ => cover35
  | 36, _ => cover36
  | 37, _ => cover37
  | 38, _ => cover38
  | 39, _ => cover39
  | 40, _ => cover40
  | 41, _ => cover41
  | 42, _ => cover42
  | 43, _ => cover43
  | 44, _ => cover44
  | 45, _ => cover45
  | 46, _ => cover46
  | 47, _ => cover47
  | 48, _ => cover48
  | 49, _ => cover49
  | 50, _ => cover50
  | 51, _ => cover51
  | 52, _ => cover52
  | 53, _ => cover53
  | 54, _ => cover54
  | 55, _ => cover55
  | 56, _ => cover56
  | 57, _ => cover57
  | 58, _ => cover58
  | 59, _ => cover59
  | 60, _ => cover60
  | 61, _ => cover61
  | 62, _ => cover62
  | 63, _ => cover63
  | 64, _ => cover64
  | 65, _ => cover65
  | 66, _ => cover66
  | 67, _ => cover67
  | 68, _ => cover68
  | 69, _ => cover69
  | 70, _ => cover70
  | 71, _ => cover71
  | 72, _ => cover72
  | 73, _ => cover73
  | 74, _ => cover74
  | 75, _ => cover75
  | 76, _ => cover76
  | 77, _ => cover77
  | 78, _ => cover78
  | 79, _ => cover79
  | 80, _ => cover80
  | 81, _ => cover81
  | 82, _ => cover82
  | 83, _ => cover83
  | 84, _ => cover84
  | 85, _ => cover85
  | 86, _ => cover86
  | 87, _ => cover87
  | 88, _ => cover88
  | 89, _ => cover89
  | 90, _ => cover90
  | 91, _ => cover91
  | 92, _ => cover92
  | 93, _ => cover93
  | 94, _ => cover94
  | 95, _ => cover95
  | 96, _ => cover96
  | 97, _ => cover97
  | 98, _ => cover98
  | 99, _ => cover99
  | 100, _ => cover100
  | 101, _ => cover101
  | 102, _ => cover102
  | 103, _ => cover103
  | 104, _ => cover104
  | 105, _ => cover105
  | 106, _ => cover106
  | 107, _ => cover107
  | 108, _ => cover108
  | 109, _ => cover109
  | 110, _ => cover110
  | 111, _ => cover111
  | 112, _ => cover112
  | 113, _ => cover113
  | 114, _ => cover114
  | 115, _ => cover115
  | 116, _ => cover116
  | 117, _ => cover117
  | 118, _ => cover118
  | 119, _ => cover119
  | 120, _ => cover120
  | 121, _ => cover121
  | 122, _ => cover122
  | 123, _ => cover123
  | 124, _ => cover124
  | 125, _ => cover125
  | 126, _ => cover126
  | 127, _ => cover127
  | 128, _ => cover128
  | 129, _ => cover129
  | 130, _ => cover130
  | 131, _ => cover131
  | 132, _ => cover132
  | 133, _ => cover133
  | 134, _ => cover134
  | 135, _ => cover135
  | 136, _ => cover136
  | 137, _ => cover137
  | 138, _ => cover138
  | 139, _ => cover139
  | 140, _ => cover140
  | 141, _ => cover141
  | 142, _ => cover142
  | 143, _ => cover143
  | 144, _ => cover144
  | 145, _ => cover145
  | 146, _ => cover146
  | 147, _ => cover147
  | 148, _ => cover148
  | 149, _ => cover149
  | 150, _ => cover150
  | 151, _ => cover151
  | 152, _ => cover152
  | 153, _ => cover153
  | 154, _ => cover154
  | 155, _ => cover155
  | 156, _ => cover156
  | 157, _ => cover157
  | 158, _ => cover158
  | 159, _ => cover159
  | 160, _ => cover160
  | 161, _ => cover161
  | 162, _ => cover162
  | 163, _ => cover163
  | 164, _ => cover164
  | 165, _ => cover165
  | 166, _ => cover166
  | 167, _ => cover167
  | 168, _ => cover168
  | 169, _ => cover169
  | 170, _ => cover170
  | 171, _ => cover171
  | 172, _ => cover172
  | 173, _ => cover173
  | 174, _ => cover174
  | 175, _ => cover175
  | 176, _ => cover176
  | 177, _ => cover177
  | 178, _ => cover178
  | 179, _ => cover179
  | 180, _ => cover180
  | 181, _ => cover181
  | 182, _ => cover182
  | 183, _ => cover183
  | 184, _ => cover184
  | 185, _ => cover185
  | 186, _ => cover186
  | 187, _ => cover187
  | 188, _ => cover188
  | 189, _ => cover189
  | 190, _ => cover190
  | 191, _ => cover191
  | 192, _ => cover192
  | 193, _ => cover193
  | 194, _ => cover194
  | 195, _ => cover195
  | 196, _ => cover196
  | 197, _ => cover197
  | 198, _ => cover198
  | 199, _ => cover199
  | 200, _ => cover200
  | 201, _ => cover201
  | 202, _ => cover202
  | 203, _ => cover203
  | 204, _ => cover204
  | 205, _ => cover205
  | 206, _ => cover206
  | 207, _ => cover207
  | 208, _ => cover208
  | 209, _ => cover209
  | 210, _ => cover210
  | 211, _ => cover211
  | 212, _ => cover212
  | 213, _ => cover213
  | 214, _ => cover214
  | 215, _ => cover215
  | 216, _ => cover216
  | 217, _ => cover217
  | 218, _ => cover218
  | j+219, h => by omega

theorem cover_valid {i : ℕ} (hi : i ≤ 7001) : lookupOK i = true := by
  have h := cover_blocks (i/32) (by omega)
  have hm := tableRange_hit (j := i%32) h (Nat.mod_lt _ (by decide))
  have he : i/32*32+i%32 = i := by omega
  simpa only [he] using hm

end W9061584.Search
