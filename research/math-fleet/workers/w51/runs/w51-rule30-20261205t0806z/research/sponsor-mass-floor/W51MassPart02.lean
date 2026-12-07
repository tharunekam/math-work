module

public import W51MassWindow

@[expose] public section
namespace W51.MassWindow
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem b48 : walk 42 1024 49152 2459074693931 = 567151296512 := by decide +kernel
private theorem b49 : walk 42 1024 50176 567151296512 = 3769464485297 := by decide +kernel
private theorem b50 : walk 42 1024 51200 3769464485297 = 2556061902409 := by decide +kernel
private theorem b49_51 : walk 42 2048 50176 567151296512 = 2556061902409 := by
  have split := walk_add 42 1024 1024 50176 567151296512
  rw [b49, b50] at split
  exact split
private theorem b48_51 : walk 42 3072 49152 2459074693931 = 2556061902409 := by
  have split := walk_add 42 1024 2048 49152 2459074693931
  rw [b48, b49_51] at split
  exact split
private theorem b51 : walk 42 1024 52224 2556061902409 = 1099959077449 := by decide +kernel
private theorem b52 : walk 42 1024 53248 1099959077449 = 1766685612373 := by decide +kernel
private theorem b53 : walk 42 1024 54272 1766685612373 = 2211223994671 := by decide +kernel
private theorem b52_54 : walk 42 2048 53248 1099959077449 = 2211223994671 := by
  have split := walk_add 42 1024 1024 53248 1099959077449
  rw [b52, b53] at split
  exact split
private theorem b51_54 : walk 42 3072 52224 2556061902409 = 2211223994671 := by
  have split := walk_add 42 1024 2048 52224 2556061902409
  rw [b51, b52_54] at split
  exact split
private theorem b48_54 : walk 42 6144 49152 2459074693931 = 2211223994671 := by
  have split := walk_add 42 3072 3072 49152 2459074693931
  rw [b48_51, b51_54] at split
  exact split
private theorem b54 : walk 42 1024 55296 2211223994671 = 577127713579 := by decide +kernel
private theorem b55 : walk 42 1024 56320 577127713579 = 3374502248448 := by decide +kernel
private theorem b56 : walk 42 1024 57344 3374502248448 = 2994992018865 := by decide +kernel
private theorem b55_57 : walk 42 2048 56320 577127713579 = 2994992018865 := by
  have split := walk_add 42 1024 1024 56320 577127713579
  rw [b55, b56] at split
  exact split
private theorem b54_57 : walk 42 3072 55296 2211223994671 = 2994992018865 := by
  have split := walk_add 42 1024 2048 55296 2211223994671
  rw [b54, b55_57] at split
  exact split
private theorem b57 : walk 42 1024 58368 2994992018865 = 4326282061385 := by decide +kernel
private theorem b58 : walk 42 1024 59392 4326282061385 = 274672618057 := by decide +kernel
private theorem b59 : walk 42 1024 60416 274672618057 = 3904702191957 := by decide +kernel
private theorem b58_60 : walk 42 2048 59392 4326282061385 = 3904702191957 := by
  have split := walk_add 42 1024 1024 59392 4326282061385
  rw [b58, b59] at split
  exact split
private theorem b57_60 : walk 42 3072 58368 2994992018865 = 3904702191957 := by
  have split := walk_add 42 1024 2048 58368 2994992018865
  rw [b57, b58_60] at split
  exact split
private theorem b54_60 : walk 42 6144 55296 2211223994671 = 3904702191957 := by
  have split := walk_add 42 3072 3072 55296 2211223994671
  rw [b54_57, b57_60] at split
  exact split
private theorem b48_60 : walk 42 12288 49152 2459074693931 = 3904702191957 := by
  have split := walk_add 42 6144 6144 49152 2459074693931
  rw [b48_54, b54_60] at split
  exact split
private theorem b60 : walk 42 1024 61440 3904702191957 = 155837301039 := by decide +kernel
private theorem b61 : walk 42 1024 62464 155837301039 = 3257517083435 := by decide +kernel
private theorem b62 : walk 42 1024 63488 3257517083435 = 1909049655296 := by decide +kernel
private theorem b61_63 : walk 42 2048 62464 155837301039 = 1909049655296 := by
  have split := walk_add 42 1024 1024 62464 155837301039
  rw [b61, b62] at split
  exact split
private theorem b60_63 : walk 42 3072 61440 3904702191957 = 1909049655296 := by
  have split := walk_add 42 1024 2048 61440 3904702191957
  rw [b60, b61_63] at split
  exact split
private theorem b63 : walk 42 1024 64512 1909049655296 = 930921018801 := by decide +kernel
private theorem b64 : walk 42 1024 65536 930921018801 = 3785297061449 := by decide +kernel
private theorem b65 : walk 42 1024 66560 3785297061449 = 1506473118281 := by decide +kernel
private theorem b64_66 : walk 42 2048 65536 930921018801 = 1506473118281 := by
  have split := walk_add 42 1024 1024 65536 930921018801
  rw [b64, b65] at split
  exact split
private theorem b63_66 : walk 42 3072 64512 1909049655296 = 1506473118281 := by
  have split := walk_add 42 1024 2048 64512 1909049655296
  rw [b63, b64_66] at split
  exact split
private theorem b60_66 : walk 42 6144 61440 3904702191957 = 1506473118281 := by
  have split := walk_add 42 3072 3072 61440 3904702191957
  rw [b60_63, b63_66] at split
  exact split
private theorem b66 : walk 42 1024 67584 1506473118281 = 2712801057109 := by decide +kernel
private theorem b67 : walk 42 1024 68608 2712801057109 = 3763491864879 := by decide +kernel
private theorem b68 : walk 42 1024 69632 3763491864879 = 368870034219 := by decide +kernel
private theorem b67_69 : walk 42 2048 68608 2712801057109 = 368870034219 := by
  have split := walk_add 42 1024 1024 68608 2712801057109
  rw [b67, b68] at split
  exact split
private theorem b66_69 : walk 42 3072 67584 1506473118281 = 368870034219 := by
  have split := walk_add 42 1024 2048 67584 1506473118281
  rw [b66, b67_69] at split
  exact split
private theorem b69 : walk 42 1024 70656 368870034219 = 3825744347136 := by decide +kernel
private theorem b70 : walk 42 1024 71680 3825744347136 = 2437101352369 := by decide +kernel
private theorem b71 : walk 42 1024 72704 2437101352369 = 1271903905353 := by decide +kernel
private theorem b70_72 : walk 42 2048 71680 3825744347136 = 1271903905353 := by
  have split := walk_add 42 1024 1024 71680 3825744347136
  rw [b70, b71] at split
  exact split
private theorem b69_72 : walk 42 3072 70656 368870034219 = 1271903905353 := by
  have split := walk_add 42 1024 2048 70656 368870034219
  rw [b69, b70_72] at split
  exact split
private theorem b66_72 : walk 42 6144 67584 1506473118281 = 1271903905353 := by
  have split := walk_add 42 3072 3072 67584 1506473118281
  rw [b66_69, b69_72] at split
  exact split
private theorem b60_72 : walk 42 12288 61440 3904702191957 = 1271903905353 := by
  have split := walk_add 42 6144 6144 61440 3904702191957
  rw [b60_66, b66_72] at split
  exact split
theorem segment2 : walk 42 24576 49152 2459074693931 = 1271903905353 := by
  have split := walk_add 42 12288 12288 49152 2459074693931
  rw [b48_60, b60_72] at split
  exact split

#print axioms segment2

end W51.MassWindow
