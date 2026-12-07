module

public import W51MassWindow

@[expose] public section
namespace W51.MassWindow
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem b0 : walk 42 1024 0 131072 = 2995260454321 := by decide +kernel
private theorem b1 : walk 42 1024 1024 2995260454321 = 1056469771849 := by decide +kernel
private theorem b2 : walk 42 1024 2048 1056469771849 = 3146126690889 := by decide +kernel
private theorem b1_3 : walk 42 2048 1024 2995260454321 = 3146126690889 := by
  have split := walk_add 42 1024 1024 1024 2995260454321
  rw [b1, b2] at split
  exact split
private theorem b0_3 : walk 42 3072 0 131072 = 3146126690889 := by
  have split := walk_add 42 1024 2048 0 131072
  rw [b0, b1_3] at split
  exact split
private theorem b3 : walk 42 1024 3072 3146126690889 = 1530390583637 := by decide +kernel
private theorem b4 : walk 42 1024 4096 1530390583637 = 2078640472367 := by decide +kernel
private theorem b5 : walk 42 1024 5120 2078640472367 = 3029078510379 := by decide +kernel
private theorem b4_6 : walk 42 2048 4096 1530390583637 = 3029078510379 := by
  have split := walk_add 42 1024 1024 4096 1530390583637
  rw [b4, b5] at split
  exact split
private theorem b3_6 : walk 42 3072 3072 3146126690889 = 3029078510379 := by
  have split := walk_add 42 1024 2048 3072 3146126690889
  rw [b3, b4_6] at split
  exact split
private theorem b0_6 : walk 42 6144 0 131072 = 3029078510379 := by
  have split := walk_add 42 3072 3072 0 131072
  rw [b0_3, b3_6] at split
  exact split
private theorem b6 : walk 42 1024 6144 3029078510379 = 2356531560448 := by decide +kernel
private theorem b7 : walk 42 1024 7168 2356531560448 = 2925664892337 := by decide +kernel
private theorem b8 : walk 42 1024 8192 2925664892337 = 778014647881 := by decide +kernel
private theorem b7_9 : walk 42 2048 7168 2356531560448 = 778014647881 := by
  have split := walk_add 42 1024 1024 7168 2356531560448
  rw [b7, b8] at split
  exact split
private theorem b6_9 : walk 42 3072 6144 3029078510379 = 778014647881 := by
  have split := walk_add 42 1024 2048 6144 3029078510379
  rw [b6, b7_9] at split
  exact split
private theorem b9 : walk 42 1024 9216 778014647881 = 3684289972809 := by decide +kernel
private theorem b10 : walk 42 1024 10240 3684289972809 = 3212896311637 := by decide +kernel
private theorem b11 : walk 42 1024 11264 3212896311637 = 3706315112751 := by decide +kernel
private theorem b10_12 : walk 42 2048 10240 3684289972809 = 3706315112751 := by
  have split := walk_add 42 1024 1024 10240 3684289972809
  rw [b10, b11] at split
  exact split
private theorem b9_12 : walk 42 3072 9216 778014647881 = 3706315112751 := by
  have split := walk_add 42 1024 2048 9216 778014647881
  rw [b9, b10_12] at split
  exact split
private theorem b6_12 : walk 42 6144 6144 3029078510379 = 3706315112751 := by
  have split := walk_add 42 3072 3072 6144 3029078510379
  rw [b6_9, b9_12] at split
  exact split
private theorem b0_12 : walk 42 12288 0 131072 = 3706315112751 := by
  have split := walk_add 42 6144 6144 0 131072
  rw [b0_6, b6_12] at split
  exact split
private theorem b12 : walk 42 1024 12288 3706315112751 = 4114349951787 := by decide +kernel
private theorem b13 : walk 42 1024 13312 4114349951787 = 3105532018688 := by decide +kernel
private theorem b14 : walk 42 1024 14336 3105532018688 = 660327069105 := by decide +kernel
private theorem b13_15 : walk 42 2048 13312 4114349951787 = 660327069105 := by
  have split := walk_add 42 1024 1024 13312 4114349951787
  rw [b13, b14] at split
  exact split
private theorem b12_15 : walk 42 3072 12288 3706315112751 = 660327069105 := by
  have split := walk_add 42 1024 2048 12288 3706315112751
  rw [b12, b13_15] at split
  exact split
private theorem b15 : walk 42 1024 15360 660327069105 = 2521470953033 := by decide +kernel
private theorem b16 : walk 42 1024 16384 2521470953033 = 55585245769 := by decide +kernel
private theorem b17 : walk 42 1024 17408 55585245769 = 3011464337749 := by decide +kernel
private theorem b16_18 : walk 42 2048 16384 2521470953033 = 3011464337749 := by
  have split := walk_add 42 1024 1024 16384 2521470953033
  rw [b16, b17] at split
  exact split
private theorem b15_18 : walk 42 3072 15360 660327069105 = 3011464337749 := by
  have split := walk_add 42 1024 2048 15360 660327069105
  rw [b15, b16_18] at split
  exact split
private theorem b12_18 : walk 42 6144 12288 3706315112751 = 3011464337749 := by
  have split := walk_add 42 3072 3072 12288 3706315112751
  rw [b12_15, b15_18] at split
  exact split
private theorem b18 : walk 42 1024 18432 3011464337749 = 2537608479023 := by decide +kernel
private theorem b19 : walk 42 1024 19456 2537608479023 = 265856355115 := by decide +kernel
private theorem b20 : walk 42 1024 20480 265856355115 = 2813117202432 := by decide +kernel
private theorem b19_21 : walk 42 2048 19456 2537608479023 = 2813117202432 := by
  have split := walk_add 42 1024 1024 19456 2537608479023
  rw [b19, b20] at split
  exact split
private theorem b18_21 : walk 42 3072 18432 3011464337749 = 2813117202432 := by
  have split := walk_add 42 1024 2048 18432 3011464337749
  rw [b18, b19_21] at split
  exact split
private theorem b21 : walk 42 1024 21504 2813117202432 = 2363097576881 := by decide +kernel
private theorem b22 : walk 42 1024 22528 2363097576881 = 3001429878345 := by decide +kernel
private theorem b23 : walk 42 1024 23552 3001429878345 = 1561701616201 := by decide +kernel
private theorem b22_24 : walk 42 2048 22528 2363097576881 = 1561701616201 := by
  have split := walk_add 42 1024 1024 22528 2363097576881
  rw [b22, b23] at split
  exact split
private theorem b21_24 : walk 42 3072 21504 2813117202432 = 1561701616201 := by
  have split := walk_add 42 1024 2048 21504 2813117202432
  rw [b21, b22_24] at split
  exact split
private theorem b18_24 : walk 42 6144 18432 3011464337749 = 1561701616201 := by
  have split := walk_add 42 3072 3072 18432 3011464337749
  rw [b18_21, b21_24] at split
  exact split
private theorem b12_24 : walk 42 12288 12288 3706315112751 = 1561701616201 := by
  have split := walk_add 42 6144 6144 12288 3706315112751
  rw [b12_18, b18_24] at split
  exact split
theorem segment0 : walk 42 24576 0 131072 = 1561701616201 := by
  have split := walk_add 42 12288 12288 0 131072
  rw [b0_12, b12_24] at split
  exact split

#print axioms segment0

end W51.MassWindow
