module

public import W51MassWindow

@[expose] public section
namespace W51.MassWindow
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem b24 : walk 42 1024 24576 1561701616201 = 4114791209301 := by decide +kernel
private theorem b25 : walk 42 1024 25600 4114791209301 = 2395135836463 := by decide +kernel
private theorem b26 : walk 42 1024 26624 2395135836463 = 3418483460907 := by decide +kernel
private theorem b25_27 : walk 42 2048 25600 4114791209301 = 3418483460907 := by
  have split := walk_add 42 1024 1024 25600 4114791209301
  rw [b25, b26] at split
  exact split
private theorem b24_27 : walk 42 3072 24576 1561701616201 = 3418483460907 := by
  have split := walk_add 42 1024 2048 24576 1561701616201
  rw [b24, b25_27] at split
  exact split
private theorem b27 : walk 42 1024 27648 3418483460907 = 1895053787136 := by decide +kernel
private theorem b28 : walk 42 1024 28672 1895053787136 = 4049171609009 := by decide +kernel
private theorem b29 : walk 42 1024 29696 4049171609009 = 3642342073929 := by decide +kernel
private theorem b28_30 : walk 42 2048 28672 1895053787136 = 3642342073929 := by
  have split := walk_add 42 1024 1024 28672 1895053787136
  rw [b28, b29] at split
  exact split
private theorem b27_30 : walk 42 3072 27648 3418483460907 = 3642342073929 := by
  have split := walk_add 42 1024 2048 27648 3418483460907
  rw [b27, b28_30] at split
  exact split
private theorem b24_30 : walk 42 6144 24576 1561701616201 = 3642342073929 := by
  have split := walk_add 42 3072 3072 24576 1561701616201
  rw [b24_27, b27_30] at split
  exact split
private theorem b30 : walk 42 1024 30720 3642342073929 = 4116822854217 := by decide +kernel
private theorem b31 : walk 42 1024 31744 4116822854217 = 523791178069 := by decide +kernel
private theorem b32 : walk 42 1024 32768 523791178069 = 2203764949295 := by decide +kernel
private theorem b31_33 : walk 42 2048 31744 4116822854217 = 2203764949295 := by
  have split := walk_add 42 1024 1024 31744 4116822854217
  rw [b31, b32] at split
  exact split
private theorem b30_33 : walk 42 3072 30720 3642342073929 = 2203764949295 := by
  have split := walk_add 42 1024 2048 30720 3642342073929
  rw [b30, b31_33] at split
  exact split
private theorem b33 : walk 42 1024 33792 2203764949295 = 4270290504491 := by decide +kernel
private theorem b34 : walk 42 1024 34816 4270290504491 = 3912215691264 := by decide +kernel
private theorem b35 : walk 42 1024 35840 3912215691264 = 4111042311601 := by decide +kernel
private theorem b34_36 : walk 42 2048 34816 4270290504491 = 4111042311601 := by
  have split := walk_add 42 1024 1024 34816 4270290504491
  rw [b34, b35] at split
  exact split
private theorem b33_36 : walk 42 3072 33792 2203764949295 = 4111042311601 := by
  have split := walk_add 42 1024 2048 33792 2203764949295
  rw [b33, b34_36] at split
  exact split
private theorem b30_36 : walk 42 6144 30720 3642342073929 = 4111042311601 := by
  have split := walk_add 42 3072 3072 30720 3642342073929
  rw [b30_33, b33_36] at split
  exact split
private theorem b24_36 : walk 42 12288 24576 1561701616201 = 4111042311601 := by
  have split := walk_add 42 6144 6144 24576 1561701616201
  rw [b24_30, b30_36] at split
  exact split
private theorem b36 : walk 42 1024 36864 4111042311601 = 2057612912201 := by decide +kernel
private theorem b37 : walk 42 1024 37888 2057612912201 = 1193578039881 := by decide +kernel
private theorem b38 : walk 42 1024 38912 1193578039881 = 2625593088341 := by decide +kernel
private theorem b37_39 : walk 42 2048 37888 2057612912201 = 2625593088341 := by
  have split := walk_add 42 1024 1024 37888 2057612912201
  rw [b37, b38] at split
  exact split
private theorem b36_39 : walk 42 3072 36864 4111042311601 = 2625593088341 := by
  have split := walk_add 42 1024 2048 36864 4111042311601
  rw [b36, b37_39] at split
  exact split
private theorem b39 : walk 42 1024 39936 2625593088341 = 1763949707567 := by decide +kernel
private theorem b40 : walk 42 1024 40960 1763949707567 = 2759119997739 := by decide +kernel
private theorem b41 : walk 42 1024 41984 2759119997739 = 3509091172352 := by decide +kernel
private theorem b40_42 : walk 42 2048 40960 1763949707567 = 3509091172352 := by
  have split := walk_add 42 1024 1024 40960 1763949707567
  rw [b40, b41] at split
  exact split
private theorem b39_42 : walk 42 3072 39936 2625593088341 = 3509091172352 := by
  have split := walk_add 42 1024 2048 39936 2625593088341
  rw [b39, b40_42] at split
  exact split
private theorem b36_42 : walk 42 6144 36864 4111042311601 = 3509091172352 := by
  have split := walk_add 42 3072 3072 36864 4111042311601
  rw [b36_39, b39_42] at split
  exact split
private theorem b42 : walk 42 1024 43008 3509091172352 = 2530080683441 := by decide +kernel
private theorem b43 : walk 42 1024 44032 2530080683441 = 2258571978313 := by decide +kernel
private theorem b44 : walk 42 1024 45056 2258571978313 = 4210261461577 := by decide +kernel
private theorem b43_45 : walk 42 2048 44032 2530080683441 = 4210261461577 := by
  have split := walk_add 42 1024 1024 44032 2530080683441
  rw [b43, b44] at split
  exact split
private theorem b42_45 : walk 42 3072 43008 3509091172352 = 4210261461577 := by
  have split := walk_add 42 1024 2048 43008 3509091172352
  rw [b42, b43_45] at split
  exact split
private theorem b45 : walk 42 1024 46080 4210261461577 = 2855939545429 := by decide +kernel
private theorem b46 : walk 42 1024 47104 2855939545429 = 3583265243439 := by decide +kernel
private theorem b47 : walk 42 1024 48128 3583265243439 = 2459074693931 := by decide +kernel
private theorem b46_48 : walk 42 2048 47104 2855939545429 = 2459074693931 := by
  have split := walk_add 42 1024 1024 47104 2855939545429
  rw [b46, b47] at split
  exact split
private theorem b45_48 : walk 42 3072 46080 4210261461577 = 2459074693931 := by
  have split := walk_add 42 1024 2048 46080 4210261461577
  rw [b45, b46_48] at split
  exact split
private theorem b42_48 : walk 42 6144 43008 3509091172352 = 2459074693931 := by
  have split := walk_add 42 3072 3072 43008 3509091172352
  rw [b42_45, b45_48] at split
  exact split
private theorem b36_48 : walk 42 12288 36864 4111042311601 = 2459074693931 := by
  have split := walk_add 42 6144 6144 36864 4111042311601
  rw [b36_42, b42_48] at split
  exact split
theorem segment1 : walk 42 24576 24576 1561701616201 = 2459074693931 := by
  have split := walk_add 42 12288 12288 24576 1561701616201
  rw [b24_36, b36_48] at split
  exact split

#print axioms segment1

end W51.MassWindow
