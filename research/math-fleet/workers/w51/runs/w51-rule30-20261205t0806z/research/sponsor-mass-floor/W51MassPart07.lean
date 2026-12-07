module

public import W51MassWindow

@[expose] public section
namespace W51.MassWindow
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem b168 : walk 42 1024 172032 1861063147520 = 1351630157233 := by decide +kernel
private theorem b169 : walk 42 1024 173056 1351630157233 = 4339703834185 := by decide +kernel
private theorem b168_170 : walk 42 2048 172032 1861063147520 = 4339703834185 := by
  have split := walk_add 42 1024 1024 172032 1861063147520
  rw [b168, b169] at split
  exact split
private theorem b170 : walk 42 1024 174080 4339703834185 = 2403365784137 := by decide +kernel
private theorem b171 : walk 42 1024 175104 2403365784137 = 3590632708437 := by decide +kernel
private theorem b170_172 : walk 42 2048 174080 4339703834185 = 3590632708437 := by
  have split := walk_add 42 1024 1024 174080 4339703834185
  rw [b170, b171] at split
  exact split
private theorem b168_172 : walk 42 4096 172032 1861063147520 = 3590632708437 := by
  have split := walk_add 42 2048 2048 172032 1861063147520
  rw [b168_170, b170_172] at split
  exact split
private theorem b172 : walk 42 1024 176128 3590632708437 = 1838927610159 := by decide +kernel
private theorem b173 : walk 42 1024 177152 1838927610159 = 1727971855147 := by decide +kernel
private theorem b172_174 : walk 42 2048 176128 3590632708437 = 1727971855147 := by
  have split := walk_add 42 1024 1024 176128 3590632708437
  rw [b172, b173] at split
  exact split
private theorem b174 : walk 42 1024 178176 1727971855147 = 2622551097344 := by decide +kernel
private theorem b175 : walk 42 1024 179200 2622551097344 = 2007347197361 := by decide +kernel
private theorem b176 : walk 42 1024 180224 2007347197361 = 3938305271369 := by decide +kernel
private theorem b175_177 : walk 42 2048 179200 2622551097344 = 3938305271369 := by
  have split := walk_add 42 1024 1024 179200 2622551097344
  rw [b175, b176] at split
  exact split
private theorem b174_177 : walk 42 3072 178176 1727971855147 = 3938305271369 := by
  have split := walk_add 42 1024 2048 178176 1727971855147
  rw [b174, b175_177] at split
  exact split
private theorem b172_177 : walk 42 5120 176128 3590632708437 = 3938305271369 := by
  have split := walk_add 42 2048 3072 176128 3590632708437
  rw [b172_174, b174_177] at split
  exact split
private theorem b168_177 : walk 42 9216 172032 1861063147520 = 3938305271369 := by
  have split := walk_add 42 4096 5120 172032 1861063147520
  rw [b168_172, b172_177] at split
  exact split
private theorem b177 : walk 42 1024 181248 3938305271369 = 1065702099529 := by decide +kernel
private theorem b178 : walk 42 1024 182272 1065702099529 = 2215121721685 := by decide +kernel
private theorem b177_179 : walk 42 2048 181248 3938305271369 = 2215121721685 := by
  have split := walk_add 42 1024 1024 181248 3938305271369
  rw [b177, b178] at split
  exact split
private theorem b179 : walk 42 1024 183296 2215121721685 = 659841122607 := by decide +kernel
private theorem b180 : walk 42 1024 184320 659841122607 = 2734860143403 := by decide +kernel
private theorem b179_181 : walk 42 2048 183296 2215121721685 = 2734860143403 := by
  have split := walk_add 42 1024 1024 183296 2215121721685
  rw [b179, b180] at split
  exact split
private theorem b177_181 : walk 42 4096 181248 3938305271369 = 2734860143403 := by
  have split := walk_add 42 2048 2048 181248 3938305271369
  rw [b177_179, b179_181] at split
  exact split
private theorem b181 : walk 42 1024 185344 2734860143403 = 783296888832 := by decide +kernel
private theorem b182 : walk 42 1024 186368 783296888832 = 1690313913777 := by decide +kernel
private theorem b181_183 : walk 42 2048 185344 2734860143403 = 1690313913777 := by
  have split := walk_add 42 1024 1024 185344 2734860143403
  rw [b181, b182] at split
  exact split
private theorem b183 : walk 42 1024 187392 1690313913777 = 192256501321 := by decide +kernel
private theorem b184 : walk 42 1024 188416 192256501321 = 312477977161 := by decide +kernel
private theorem b185 : walk 42 1022 189440 312477977161 = 2917378752854 := by decide +kernel
private theorem b184_186 : walk 42 2046 188416 192256501321 = 2917378752854 := by
  have split := walk_add 42 1024 1022 188416 192256501321
  rw [b184, b185] at split
  exact split
private theorem b183_186 : walk 42 3070 187392 1690313913777 = 2917378752854 := by
  have split := walk_add 42 1024 2046 187392 1690313913777
  rw [b183, b184_186] at split
  exact split
private theorem b181_186 : walk 42 5118 185344 2734860143403 = 2917378752854 := by
  have split := walk_add 42 2048 3070 185344 2734860143403
  rw [b181_183, b183_186] at split
  exact split
private theorem b177_186 : walk 42 9214 181248 3938305271369 = 2917378752854 := by
  have split := walk_add 42 4096 5118 181248 3938305271369
  rw [b177_181, b181_186] at split
  exact split
theorem segment7 : walk 42 18430 172032 1861063147520 = 2917378752854 := by
  have split := walk_add 42 9216 9214 172032 1861063147520
  rw [b168_177, b177_186] at split
  exact split

#print axioms segment7

end W51.MassWindow
