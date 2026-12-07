module

public import W51MassWindow

@[expose] public section
namespace W51.MassWindow
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem b72 : walk 42 1024 73728 1271903905353 = 3897165056585 := by decide +kernel
private theorem b73 : walk 42 1024 74752 3897165056585 = 4100506982741 := by decide +kernel
private theorem b74 : walk 42 1024 75776 4100506982741 = 836532994351 := by decide +kernel
private theorem b73_75 : walk 42 2048 74752 3897165056585 = 836532994351 := by
  have split := walk_add 42 1024 1024 74752 3897165056585
  rw [b73, b74] at split
  exact split
private theorem b72_75 : walk 42 3072 73728 1271903905353 = 836532994351 := by
  have split := walk_add 42 1024 2048 73728 1271903905353
  rw [b72, b73_75] at split
  exact split
private theorem b75 : walk 42 1024 76800 836532994351 = 4326479498027 := by decide +kernel
private theorem b76 : walk 42 1024 77824 4326479498027 = 3715328770048 := by decide +kernel
private theorem b77 : walk 42 1024 78848 3715328770048 = 959448577457 := by decide +kernel
private theorem b76_78 : walk 42 2048 77824 4326479498027 = 959448577457 := by
  have split := walk_add 42 1024 1024 77824 4326479498027
  rw [b76, b77] at split
  exact split
private theorem b75_78 : walk 42 3072 76800 836532994351 = 959448577457 := by
  have split := walk_add 42 1024 2048 76800 836532994351
  rw [b75, b76_78] at split
  exact split
private theorem b72_78 : walk 42 6144 73728 1271903905353 = 959448577457 := by
  have split := walk_add 42 3072 3072 73728 1271903905353
  rw [b72_75, b75_78] at split
  exact split
private theorem b78 : walk 42 1024 79872 959448577457 = 4233280185929 := by decide +kernel
private theorem b79 : walk 42 1024 80896 4233280185929 = 3980573510217 := by decide +kernel
private theorem b80 : walk 42 1024 81920 3980573510217 = 802566117717 := by decide +kernel
private theorem b79_81 : walk 42 2048 80896 4233280185929 = 802566117717 := by
  have split := walk_add 42 1024 1024 80896 4233280185929
  rw [b79, b80] at split
  exact split
private theorem b78_81 : walk 42 3072 79872 959448577457 = 802566117717 := by
  have split := walk_add 42 1024 2048 79872 959448577457
  rw [b78, b79_81] at split
  exact split
private theorem b81 : walk 42 1024 82944 802566117717 = 3133064905007 := by decide +kernel
private theorem b82 : walk 42 1024 83968 3133064905007 = 2825509538603 := by decide +kernel
private theorem b83 : walk 42 1024 84992 2825509538603 = 3831278731264 := by decide +kernel
private theorem b82_84 : walk 42 2048 83968 3133064905007 = 3831278731264 := by
  have split := walk_add 42 1024 1024 83968 3133064905007
  rw [b82, b83] at split
  exact split
private theorem b81_84 : walk 42 3072 82944 802566117717 = 3831278731264 := by
  have split := walk_add 42 1024 2048 82944 802566117717
  rw [b81, b82_84] at split
  exact split
private theorem b78_84 : walk 42 6144 79872 959448577457 = 3831278731264 := by
  have split := walk_add 42 3072 3072 79872 959448577457
  rw [b78_81, b81_84] at split
  exact split
private theorem b72_84 : walk 42 12288 73728 1271903905353 = 3831278731264 := by
  have split := walk_add 42 6144 6144 73728 1271903905353
  rw [b72_78, b78_84] at split
  exact split
private theorem b84 : walk 42 1024 86016 3831278731264 = 1875112850865 := by decide +kernel
private theorem b85 : walk 42 1024 87040 1875112850865 = 4116667524681 := by decide +kernel
private theorem b86 : walk 42 1024 88064 4116667524681 = 1035989125705 := by decide +kernel
private theorem b85_87 : walk 42 2048 87040 1875112850865 = 1035989125705 := by
  have split := walk_add 42 1024 1024 87040 1875112850865
  rw [b85, b86] at split
  exact split
private theorem b84_87 : walk 42 3072 86016 3831278731264 = 1035989125705 := by
  have split := walk_add 42 1024 2048 86016 3831278731264
  rw [b84, b85_87] at split
  exact split
private theorem b87 : walk 42 1024 89088 1035989125705 = 471983135061 := by decide +kernel
private theorem b88 : walk 42 1024 90112 471983135061 = 3689018327343 := by decide +kernel
private theorem b89 : walk 42 1024 91136 3689018327343 = 4149226113835 := by decide +kernel
private theorem b88_90 : walk 42 2048 90112 471983135061 = 4149226113835 := by
  have split := walk_add 42 1024 1024 90112 471983135061
  rw [b88, b89] at split
  exact split
private theorem b87_90 : walk 42 3072 89088 1035989125705 = 4149226113835 := by
  have split := walk_add 42 1024 2048 89088 1035989125705
  rw [b87, b88_90] at split
  exact split
private theorem b84_90 : walk 42 6144 86016 3831278731264 = 4149226113835 := by
  have split := walk_add 42 3072 3072 86016 3831278731264
  rw [b84_87, b87_90] at split
  exact split
private theorem b90 : walk 42 1024 92160 4149226113835 = 4360771338240 := by decide +kernel
private theorem b91 : walk 42 1024 93184 4360771338240 = 3796167521713 := by decide +kernel
private theorem b92 : walk 42 1024 94208 3796167521713 = 3369456985673 := by decide +kernel
private theorem b91_93 : walk 42 2048 93184 4360771338240 = 3369456985673 := by
  have split := walk_add 42 1024 1024 93184 4360771338240
  rw [b91, b92] at split
  exact split
private theorem b90_93 : walk 42 3072 92160 4149226113835 = 3369456985673 := by
  have split := walk_add 42 1024 2048 92160 4149226113835
  rw [b90, b91_93] at split
  exact split
private theorem b93 : walk 42 1024 95232 3369456985673 = 792267033161 := by decide +kernel
private theorem b94 : walk 42 1024 96256 792267033161 = 2502381214037 := by decide +kernel
private theorem b95 : walk 42 1024 97280 2502381214037 = 3691047846191 := by decide +kernel
private theorem b94_96 : walk 42 2048 96256 792267033161 = 3691047846191 := by
  have split := walk_add 42 1024 1024 96256 792267033161
  rw [b94, b95] at split
  exact split
private theorem b93_96 : walk 42 3072 95232 3369456985673 = 3691047846191 := by
  have split := walk_add 42 1024 2048 95232 3369456985673
  rw [b93, b94_96] at split
  exact split
private theorem b90_96 : walk 42 6144 92160 4149226113835 = 3691047846191 := by
  have split := walk_add 42 3072 3072 92160 4149226113835
  rw [b90_93, b93_96] at split
  exact split
private theorem b84_96 : walk 42 12288 86016 3831278731264 = 3691047846191 := by
  have split := walk_add 42 6144 6144 86016 3831278731264
  rw [b84_90, b90_96] at split
  exact split
theorem segment3 : walk 42 24576 73728 1271903905353 = 3691047846191 := by
  have split := walk_add 42 12288 12288 73728 1271903905353
  rw [b72_84, b84_96] at split
  exact split

#print axioms segment3

end W51.MassWindow
