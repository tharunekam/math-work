import W96H10FieldData

/-! Certificates for the ordering of H10 marks and exceptional sums. -/

namespace W96H10FieldFull

open W96AffineFieldGraph W96IndexedExceptions W96H10Regular
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

private theorem sortedKey_0_128 : BlockTrue sortedKey 0 128 :=
  block_of_all sortedKey 0 128 (by decide +kernel)

private theorem sortedKey_128_256 : BlockTrue sortedKey 128 256 :=
  block_of_all sortedKey 128 128 (by decide +kernel)

private theorem sortedKey_256_384 : BlockTrue sortedKey 256 384 :=
  block_of_all sortedKey 256 128 (by decide +kernel)

private theorem sortedKey_384_512 : BlockTrue sortedKey 384 512 :=
  block_of_all sortedKey 384 128 (by decide +kernel)

private theorem sortedKey_512_640 : BlockTrue sortedKey 512 640 :=
  block_of_all sortedKey 512 128 (by decide +kernel)

private theorem sortedKey_640_768 : BlockTrue sortedKey 640 768 :=
  block_of_all sortedKey 640 128 (by decide +kernel)

private theorem sortedKey_768_896 : BlockTrue sortedKey 768 896 :=
  block_of_all sortedKey 768 128 (by decide +kernel)

private theorem sortedKey_896_1024 : BlockTrue sortedKey 896 1024 :=
  block_of_all sortedKey 896 128 (by decide +kernel)

private theorem sortedKey_1024_1152 : BlockTrue sortedKey 1024 1152 :=
  block_of_all sortedKey 1024 128 (by decide +kernel)

private theorem sortedKey_1152_1280 : BlockTrue sortedKey 1152 1280 :=
  block_of_all sortedKey 1152 128 (by decide +kernel)

private theorem sortedKey_1280_1408 : BlockTrue sortedKey 1280 1408 :=
  block_of_all sortedKey 1280 128 (by decide +kernel)

private theorem sortedKey_1408_1536 : BlockTrue sortedKey 1408 1536 :=
  block_of_all sortedKey 1408 128 (by decide +kernel)

private theorem sortedKey_1536_1664 : BlockTrue sortedKey 1536 1664 :=
  block_of_all sortedKey 1536 128 (by decide +kernel)

private theorem sortedKey_1664_1792 : BlockTrue sortedKey 1664 1792 :=
  block_of_all sortedKey 1664 128 (by decide +kernel)

private theorem sortedKey_1792_1920 : BlockTrue sortedKey 1792 1920 :=
  block_of_all sortedKey 1792 128 (by decide +kernel)

private theorem sortedKey_1920_2048 : BlockTrue sortedKey 1920 2048 :=
  block_of_all sortedKey 1920 128 (by decide +kernel)

private theorem sortedKey_2048_2176 : BlockTrue sortedKey 2048 2176 :=
  block_of_all sortedKey 2048 128 (by decide +kernel)

private theorem sortedKey_2176_2304 : BlockTrue sortedKey 2176 2304 :=
  block_of_all sortedKey 2176 128 (by decide +kernel)

private theorem sortedKey_2304_2432 : BlockTrue sortedKey 2304 2432 :=
  block_of_all sortedKey 2304 128 (by decide +kernel)

private theorem sortedKey_2432_2560 : BlockTrue sortedKey 2432 2560 :=
  block_of_all sortedKey 2432 128 (by decide +kernel)

private theorem sortedKey_2560_2688 : BlockTrue sortedKey 2560 2688 :=
  block_of_all sortedKey 2560 128 (by decide +kernel)

private theorem sortedKey_2688_2816 : BlockTrue sortedKey 2688 2816 :=
  block_of_all sortedKey 2688 128 (by decide +kernel)

private theorem sortedKey_2816_2944 : BlockTrue sortedKey 2816 2944 :=
  block_of_all sortedKey 2816 128 (by decide +kernel)

private theorem sortedKey_2944_3072 : BlockTrue sortedKey 2944 3072 :=
  block_of_all sortedKey 2944 128 (by decide +kernel)

private theorem sortedKey_3072_3200 : BlockTrue sortedKey 3072 3200 :=
  block_of_all sortedKey 3072 128 (by decide +kernel)

private theorem sortedKey_3200_3328 : BlockTrue sortedKey 3200 3328 :=
  block_of_all sortedKey 3200 128 (by decide +kernel)

private theorem sortedKey_3328_3456 : BlockTrue sortedKey 3328 3456 :=
  block_of_all sortedKey 3328 128 (by decide +kernel)

private theorem sortedKey_3456_3584 : BlockTrue sortedKey 3456 3584 :=
  block_of_all sortedKey 3456 128 (by decide +kernel)

private theorem sortedKey_3584_3712 : BlockTrue sortedKey 3584 3712 :=
  block_of_all sortedKey 3584 128 (by decide +kernel)

private theorem sortedKey_3712_3840 : BlockTrue sortedKey 3712 3840 :=
  block_of_all sortedKey 3712 128 (by decide +kernel)

private theorem sortedKey_3840_3968 : BlockTrue sortedKey 3840 3968 :=
  block_of_all sortedKey 3840 128 (by decide +kernel)

private theorem sortedKey_3968_4096 : BlockTrue sortedKey 3968 4096 :=
  block_of_all sortedKey 3968 128 (by decide +kernel)

private theorem sortedKey_4096_4224 : BlockTrue sortedKey 4096 4224 :=
  block_of_all sortedKey 4096 128 (by decide +kernel)

private theorem sortedKey_4224_4352 : BlockTrue sortedKey 4224 4352 :=
  block_of_all sortedKey 4224 128 (by decide +kernel)

private theorem sortedKey_4352_4480 : BlockTrue sortedKey 4352 4480 :=
  block_of_all sortedKey 4352 128 (by decide +kernel)

private theorem sortedKey_4480_4608 : BlockTrue sortedKey 4480 4608 :=
  block_of_all sortedKey 4480 128 (by decide +kernel)

private theorem sortedKey_4608_4736 : BlockTrue sortedKey 4608 4736 :=
  block_of_all sortedKey 4608 128 (by decide +kernel)

private theorem sortedKey_4736_4864 : BlockTrue sortedKey 4736 4864 :=
  block_of_all sortedKey 4736 128 (by decide +kernel)

private theorem sortedKey_4864_4992 : BlockTrue sortedKey 4864 4992 :=
  block_of_all sortedKey 4864 128 (by decide +kernel)

private theorem sortedKey_4992_5120 : BlockTrue sortedKey 4992 5120 :=
  block_of_all sortedKey 4992 128 (by decide +kernel)

private theorem sortedKey_5120_5248 : BlockTrue sortedKey 5120 5248 :=
  block_of_all sortedKey 5120 128 (by decide +kernel)

private theorem sortedKey_5248_5376 : BlockTrue sortedKey 5248 5376 :=
  block_of_all sortedKey 5248 128 (by decide +kernel)

private theorem sortedKey_5376_5504 : BlockTrue sortedKey 5376 5504 :=
  block_of_all sortedKey 5376 128 (by decide +kernel)

private theorem sortedKey_5504_5632 : BlockTrue sortedKey 5504 5632 :=
  block_of_all sortedKey 5504 128 (by decide +kernel)

private theorem sortedKey_5632_5760 : BlockTrue sortedKey 5632 5760 :=
  block_of_all sortedKey 5632 128 (by decide +kernel)

private theorem sortedKey_5760_5888 : BlockTrue sortedKey 5760 5888 :=
  block_of_all sortedKey 5760 128 (by decide +kernel)

private theorem sortedKey_5888_6016 : BlockTrue sortedKey 5888 6016 :=
  block_of_all sortedKey 5888 128 (by decide +kernel)

private theorem sortedKey_6016_6144 : BlockTrue sortedKey 6016 6144 :=
  block_of_all sortedKey 6016 128 (by decide +kernel)

private theorem sortedKey_6144_6272 : BlockTrue sortedKey 6144 6272 :=
  block_of_all sortedKey 6144 128 (by decide +kernel)

private theorem sortedKey_6272_6400 : BlockTrue sortedKey 6272 6400 :=
  block_of_all sortedKey 6272 128 (by decide +kernel)

private theorem sortedKey_6400_6528 : BlockTrue sortedKey 6400 6528 :=
  block_of_all sortedKey 6400 128 (by decide +kernel)

private theorem sortedKey_6528_6656 : BlockTrue sortedKey 6528 6656 :=
  block_of_all sortedKey 6528 128 (by decide +kernel)

private theorem sortedKey_6656_6784 : BlockTrue sortedKey 6656 6784 :=
  block_of_all sortedKey 6656 128 (by decide +kernel)

private theorem sortedKey_6784_6912 : BlockTrue sortedKey 6784 6912 :=
  block_of_all sortedKey 6784 128 (by decide +kernel)

private theorem sortedKey_6912_7040 : BlockTrue sortedKey 6912 7040 :=
  block_of_all sortedKey 6912 128 (by decide +kernel)

private theorem sortedKey_7040_7168 : BlockTrue sortedKey 7040 7168 :=
  block_of_all sortedKey 7040 128 (by decide +kernel)

private theorem sortedKey_7168_7296 : BlockTrue sortedKey 7168 7296 :=
  block_of_all sortedKey 7168 128 (by decide +kernel)

private theorem sortedKey_7296_7424 : BlockTrue sortedKey 7296 7424 :=
  block_of_all sortedKey 7296 128 (by decide +kernel)

private theorem sortedKey_7424_7552 : BlockTrue sortedKey 7424 7552 :=
  block_of_all sortedKey 7424 128 (by decide +kernel)

private theorem sortedKey_7552_7680 : BlockTrue sortedKey 7552 7680 :=
  block_of_all sortedKey 7552 128 (by decide +kernel)

private theorem sortedKey_7680_7808 : BlockTrue sortedKey 7680 7808 :=
  block_of_all sortedKey 7680 128 (by decide +kernel)

private theorem sortedKey_7808_7936 : BlockTrue sortedKey 7808 7936 :=
  block_of_all sortedKey 7808 128 (by decide +kernel)

private theorem sortedKey_7936_8064 : BlockTrue sortedKey 7936 8064 :=
  block_of_all sortedKey 7936 128 (by decide +kernel)

private theorem sortedKey_8064_8192 : BlockTrue sortedKey 8064 8192 :=
  block_of_all sortedKey 8064 128 (by decide +kernel)

private theorem sortedKey_8192_8320 : BlockTrue sortedKey 8192 8320 :=
  block_of_all sortedKey 8192 128 (by decide +kernel)

private theorem sortedKey_8320_8448 : BlockTrue sortedKey 8320 8448 :=
  block_of_all sortedKey 8320 128 (by decide +kernel)

private theorem sortedKey_8448_8576 : BlockTrue sortedKey 8448 8576 :=
  block_of_all sortedKey 8448 128 (by decide +kernel)

private theorem sortedKey_8576_8704 : BlockTrue sortedKey 8576 8704 :=
  block_of_all sortedKey 8576 128 (by decide +kernel)

private theorem sortedKey_8704_8832 : BlockTrue sortedKey 8704 8832 :=
  block_of_all sortedKey 8704 128 (by decide +kernel)

private theorem sortedKey_8832_8960 : BlockTrue sortedKey 8832 8960 :=
  block_of_all sortedKey 8832 128 (by decide +kernel)

private theorem sortedKey_8960_9088 : BlockTrue sortedKey 8960 9088 :=
  block_of_all sortedKey 8960 128 (by decide +kernel)

private theorem sortedKey_9088_9216 : BlockTrue sortedKey 9088 9216 :=
  block_of_all sortedKey 9088 128 (by decide +kernel)

private theorem sortedKey_9216_9344 : BlockTrue sortedKey 9216 9344 :=
  block_of_all sortedKey 9216 128 (by decide +kernel)

private theorem sortedKey_9344_9472 : BlockTrue sortedKey 9344 9472 :=
  block_of_all sortedKey 9344 128 (by decide +kernel)

private theorem sortedKey_9472_9600 : BlockTrue sortedKey 9472 9600 :=
  block_of_all sortedKey 9472 128 (by decide +kernel)

private theorem sortedKey_9600_9728 : BlockTrue sortedKey 9600 9728 :=
  block_of_all sortedKey 9600 128 (by decide +kernel)

private theorem sortedKey_9728_9856 : BlockTrue sortedKey 9728 9856 :=
  block_of_all sortedKey 9728 128 (by decide +kernel)

private theorem sortedKey_9856_9984 : BlockTrue sortedKey 9856 9984 :=
  block_of_all sortedKey 9856 128 (by decide +kernel)

private theorem sortedKey_9984_10112 : BlockTrue sortedKey 9984 10112 :=
  block_of_all sortedKey 9984 128 (by decide +kernel)

private theorem sortedKey_10112_10240 : BlockTrue sortedKey 10112 10240 :=
  block_of_all sortedKey 10112 128 (by decide +kernel)

private theorem sortedKey_10240_10368 : BlockTrue sortedKey 10240 10368 :=
  block_of_all sortedKey 10240 128 (by decide +kernel)

private theorem sortedKey_10368_10496 : BlockTrue sortedKey 10368 10496 :=
  block_of_all sortedKey 10368 128 (by decide +kernel)

private theorem sortedKey_10496_10624 : BlockTrue sortedKey 10496 10624 :=
  block_of_all sortedKey 10496 128 (by decide +kernel)

private theorem sortedKey_10624_10752 : BlockTrue sortedKey 10624 10752 :=
  block_of_all sortedKey 10624 128 (by decide +kernel)

private theorem sortedKey_10752_10880 : BlockTrue sortedKey 10752 10880 :=
  block_of_all sortedKey 10752 128 (by decide +kernel)

private theorem sortedKey_10880_11008 : BlockTrue sortedKey 10880 11008 :=
  block_of_all sortedKey 10880 128 (by decide +kernel)

private theorem sortedKey_11008_11136 : BlockTrue sortedKey 11008 11136 :=
  block_of_all sortedKey 11008 128 (by decide +kernel)

private theorem sortedKey_11136_11264 : BlockTrue sortedKey 11136 11264 :=
  block_of_all sortedKey 11136 128 (by decide +kernel)

private theorem sortedKey_11264_11392 : BlockTrue sortedKey 11264 11392 :=
  block_of_all sortedKey 11264 128 (by decide +kernel)

private theorem sortedKey_11392_11520 : BlockTrue sortedKey 11392 11520 :=
  block_of_all sortedKey 11392 128 (by decide +kernel)

private theorem sortedKey_11520_11648 : BlockTrue sortedKey 11520 11648 :=
  block_of_all sortedKey 11520 128 (by decide +kernel)

private theorem sortedKey_11648_11776 : BlockTrue sortedKey 11648 11776 :=
  block_of_all sortedKey 11648 128 (by decide +kernel)

private theorem sortedKey_11776_11904 : BlockTrue sortedKey 11776 11904 :=
  block_of_all sortedKey 11776 128 (by decide +kernel)

private theorem sortedKey_11904_12032 : BlockTrue sortedKey 11904 12032 :=
  block_of_all sortedKey 11904 128 (by decide +kernel)

private theorem sortedKey_12032_12160 : BlockTrue sortedKey 12032 12160 :=
  block_of_all sortedKey 12032 128 (by decide +kernel)

private theorem sortedKey_12160_12288 : BlockTrue sortedKey 12160 12288 :=
  block_of_all sortedKey 12160 128 (by decide +kernel)

private theorem sortedKey_12288_12416 : BlockTrue sortedKey 12288 12416 :=
  block_of_all sortedKey 12288 128 (by decide +kernel)

private theorem sortedKey_12416_12544 : BlockTrue sortedKey 12416 12544 :=
  block_of_all sortedKey 12416 128 (by decide +kernel)

private theorem sortedKey_12544_12672 : BlockTrue sortedKey 12544 12672 :=
  block_of_all sortedKey 12544 128 (by decide +kernel)

private theorem sortedKey_12672_12800 : BlockTrue sortedKey 12672 12800 :=
  block_of_all sortedKey 12672 128 (by decide +kernel)

private theorem sortedKey_12800_12928 : BlockTrue sortedKey 12800 12928 :=
  block_of_all sortedKey 12800 128 (by decide +kernel)

private theorem sortedKey_12928_13056 : BlockTrue sortedKey 12928 13056 :=
  block_of_all sortedKey 12928 128 (by decide +kernel)

private theorem sortedKey_13056_13184 : BlockTrue sortedKey 13056 13184 :=
  block_of_all sortedKey 13056 128 (by decide +kernel)

private theorem sortedKey_13184_13312 : BlockTrue sortedKey 13184 13312 :=
  block_of_all sortedKey 13184 128 (by decide +kernel)

private theorem sortedKey_13312_13440 : BlockTrue sortedKey 13312 13440 :=
  block_of_all sortedKey 13312 128 (by decide +kernel)

private theorem sortedKey_13440_13568 : BlockTrue sortedKey 13440 13568 :=
  block_of_all sortedKey 13440 128 (by decide +kernel)

private theorem sortedKey_13568_13696 : BlockTrue sortedKey 13568 13696 :=
  block_of_all sortedKey 13568 128 (by decide +kernel)

private theorem sortedKey_13696_13824 : BlockTrue sortedKey 13696 13824 :=
  block_of_all sortedKey 13696 128 (by decide +kernel)

private theorem sortedKey_13824_13952 : BlockTrue sortedKey 13824 13952 :=
  block_of_all sortedKey 13824 128 (by decide +kernel)

private theorem sortedKey_13952_14080 : BlockTrue sortedKey 13952 14080 :=
  block_of_all sortedKey 13952 128 (by decide +kernel)

private theorem sortedKey_14080_14208 : BlockTrue sortedKey 14080 14208 :=
  block_of_all sortedKey 14080 128 (by decide +kernel)

private theorem sortedKey_14208_14336 : BlockTrue sortedKey 14208 14336 :=
  block_of_all sortedKey 14208 128 (by decide +kernel)

private theorem sortedKey_14336_14464 : BlockTrue sortedKey 14336 14464 :=
  block_of_all sortedKey 14336 128 (by decide +kernel)

private theorem sortedKey_14464_14592 : BlockTrue sortedKey 14464 14592 :=
  block_of_all sortedKey 14464 128 (by decide +kernel)

private theorem sortedKey_14592_14720 : BlockTrue sortedKey 14592 14720 :=
  block_of_all sortedKey 14592 128 (by decide +kernel)

private theorem sortedKey_14720_14848 : BlockTrue sortedKey 14720 14848 :=
  block_of_all sortedKey 14720 128 (by decide +kernel)

private theorem sortedKey_14848_14976 : BlockTrue sortedKey 14848 14976 :=
  block_of_all sortedKey 14848 128 (by decide +kernel)

private theorem sortedKey_14976_15104 : BlockTrue sortedKey 14976 15104 :=
  block_of_all sortedKey 14976 128 (by decide +kernel)

private theorem sortedKey_15104_15232 : BlockTrue sortedKey 15104 15232 :=
  block_of_all sortedKey 15104 128 (by decide +kernel)

private theorem sortedKey_15232_15360 : BlockTrue sortedKey 15232 15360 :=
  block_of_all sortedKey 15232 128 (by decide +kernel)

private theorem sortedKey_15360_15488 : BlockTrue sortedKey 15360 15488 :=
  block_of_all sortedKey 15360 128 (by decide +kernel)

private theorem sortedKey_15488_15616 : BlockTrue sortedKey 15488 15616 :=
  block_of_all sortedKey 15488 128 (by decide +kernel)

private theorem sortedKey_15616_15744 : BlockTrue sortedKey 15616 15744 :=
  block_of_all sortedKey 15616 128 (by decide +kernel)

private theorem sortedKey_15744_15872 : BlockTrue sortedKey 15744 15872 :=
  block_of_all sortedKey 15744 128 (by decide +kernel)

private theorem sortedKey_15872_16000 : BlockTrue sortedKey 15872 16000 :=
  block_of_all sortedKey 15872 128 (by decide +kernel)

private theorem sortedKey_16000_16128 : BlockTrue sortedKey 16000 16128 :=
  block_of_all sortedKey 16000 128 (by decide +kernel)

private theorem sortedKey_16128_16256 : BlockTrue sortedKey 16128 16256 :=
  block_of_all sortedKey 16128 128 (by decide +kernel)

private theorem sortedKey_16256_16384 : BlockTrue sortedKey 16256 16384 :=
  block_of_all sortedKey 16256 128 (by decide +kernel)

private theorem sortedKey_16384_16512 : BlockTrue sortedKey 16384 16512 :=
  block_of_all sortedKey 16384 128 (by decide +kernel)

private theorem sortedKey_16512_16640 : BlockTrue sortedKey 16512 16640 :=
  block_of_all sortedKey 16512 128 (by decide +kernel)

private theorem sortedKey_16640_16768 : BlockTrue sortedKey 16640 16768 :=
  block_of_all sortedKey 16640 128 (by decide +kernel)

private theorem sortedKey_16768_16896 : BlockTrue sortedKey 16768 16896 :=
  block_of_all sortedKey 16768 128 (by decide +kernel)

private theorem sortedKey_16896_17024 : BlockTrue sortedKey 16896 17024 :=
  block_of_all sortedKey 16896 128 (by decide +kernel)

private theorem sortedKey_17024_17152 : BlockTrue sortedKey 17024 17152 :=
  block_of_all sortedKey 17024 128 (by decide +kernel)

private theorem sortedKey_17152_17280 : BlockTrue sortedKey 17152 17280 :=
  block_of_all sortedKey 17152 128 (by decide +kernel)

private theorem sortedKey_17280_17408 : BlockTrue sortedKey 17280 17408 :=
  block_of_all sortedKey 17280 128 (by decide +kernel)

private theorem sortedKey_17408_17536 : BlockTrue sortedKey 17408 17536 :=
  block_of_all sortedKey 17408 128 (by decide +kernel)

private theorem sortedKey_17536_17664 : BlockTrue sortedKey 17536 17664 :=
  block_of_all sortedKey 17536 128 (by decide +kernel)

private theorem sortedKey_17664_17792 : BlockTrue sortedKey 17664 17792 :=
  block_of_all sortedKey 17664 128 (by decide +kernel)

private theorem sortedKey_17792_17920 : BlockTrue sortedKey 17792 17920 :=
  block_of_all sortedKey 17792 128 (by decide +kernel)

private theorem sortedKey_17920_18048 : BlockTrue sortedKey 17920 18048 :=
  block_of_all sortedKey 17920 128 (by decide +kernel)

private theorem sortedKey_18048_18176 : BlockTrue sortedKey 18048 18176 :=
  block_of_all sortedKey 18048 128 (by decide +kernel)

private theorem sortedKey_18176_18304 : BlockTrue sortedKey 18176 18304 :=
  block_of_all sortedKey 18176 128 (by decide +kernel)

private theorem sortedKey_18304_18432 : BlockTrue sortedKey 18304 18432 :=
  block_of_all sortedKey 18304 128 (by decide +kernel)

private theorem sortedKey_18432_18560 : BlockTrue sortedKey 18432 18560 :=
  block_of_all sortedKey 18432 128 (by decide +kernel)

private theorem sortedKey_18560_18688 : BlockTrue sortedKey 18560 18688 :=
  block_of_all sortedKey 18560 128 (by decide +kernel)

private theorem sortedKey_18688_18816 : BlockTrue sortedKey 18688 18816 :=
  block_of_all sortedKey 18688 128 (by decide +kernel)

private theorem sortedKey_18816_18944 : BlockTrue sortedKey 18816 18944 :=
  block_of_all sortedKey 18816 128 (by decide +kernel)

private theorem sortedKey_18944_19072 : BlockTrue sortedKey 18944 19072 :=
  block_of_all sortedKey 18944 128 (by decide +kernel)

private theorem sortedKey_19072_19200 : BlockTrue sortedKey 19072 19200 :=
  block_of_all sortedKey 19072 128 (by decide +kernel)

private theorem sortedKey_19200_19328 : BlockTrue sortedKey 19200 19328 :=
  block_of_all sortedKey 19200 128 (by decide +kernel)

private theorem sortedKey_19328_19456 : BlockTrue sortedKey 19328 19456 :=
  block_of_all sortedKey 19328 128 (by decide +kernel)

private theorem sortedKey_19456_19584 : BlockTrue sortedKey 19456 19584 :=
  block_of_all sortedKey 19456 128 (by decide +kernel)

private theorem sortedKey_19584_19712 : BlockTrue sortedKey 19584 19712 :=
  block_of_all sortedKey 19584 128 (by decide +kernel)

private theorem sortedKey_19712_19840 : BlockTrue sortedKey 19712 19840 :=
  block_of_all sortedKey 19712 128 (by decide +kernel)

private theorem sortedKey_19840_19968 : BlockTrue sortedKey 19840 19968 :=
  block_of_all sortedKey 19840 128 (by decide +kernel)

private theorem sortedKey_19968_20096 : BlockTrue sortedKey 19968 20096 :=
  block_of_all sortedKey 19968 128 (by decide +kernel)

private theorem sortedKey_20096_20224 : BlockTrue sortedKey 20096 20224 :=
  block_of_all sortedKey 20096 128 (by decide +kernel)

private theorem sortedKey_20224_20352 : BlockTrue sortedKey 20224 20352 :=
  block_of_all sortedKey 20224 128 (by decide +kernel)

private theorem sortedKey_20352_20480 : BlockTrue sortedKey 20352 20480 :=
  block_of_all sortedKey 20352 128 (by decide +kernel)

private theorem sortedKey_20480_20608 : BlockTrue sortedKey 20480 20608 :=
  block_of_all sortedKey 20480 128 (by decide +kernel)

private theorem sortedKey_20608_20736 : BlockTrue sortedKey 20608 20736 :=
  block_of_all sortedKey 20608 128 (by decide +kernel)

private theorem sortedKey_20736_20864 : BlockTrue sortedKey 20736 20864 :=
  block_of_all sortedKey 20736 128 (by decide +kernel)

private theorem sortedKey_20864_20992 : BlockTrue sortedKey 20864 20992 :=
  block_of_all sortedKey 20864 128 (by decide +kernel)

private theorem sortedKey_20992_21120 : BlockTrue sortedKey 20992 21120 :=
  block_of_all sortedKey 20992 128 (by decide +kernel)

private theorem sortedKey_21120_21248 : BlockTrue sortedKey 21120 21248 :=
  block_of_all sortedKey 21120 128 (by decide +kernel)

private theorem sortedKey_21248_21376 : BlockTrue sortedKey 21248 21376 :=
  block_of_all sortedKey 21248 128 (by decide +kernel)

private theorem sortedKey_21376_21504 : BlockTrue sortedKey 21376 21504 :=
  block_of_all sortedKey 21376 128 (by decide +kernel)

private theorem sortedKey_21504_21632 : BlockTrue sortedKey 21504 21632 :=
  block_of_all sortedKey 21504 128 (by decide +kernel)

private theorem sortedKey_21632_21760 : BlockTrue sortedKey 21632 21760 :=
  block_of_all sortedKey 21632 128 (by decide +kernel)

private theorem sortedKey_21760_21888 : BlockTrue sortedKey 21760 21888 :=
  block_of_all sortedKey 21760 128 (by decide +kernel)

private theorem sortedKey_21888_22016 : BlockTrue sortedKey 21888 22016 :=
  block_of_all sortedKey 21888 128 (by decide +kernel)

private theorem sortedKey_22016_22144 : BlockTrue sortedKey 22016 22144 :=
  block_of_all sortedKey 22016 128 (by decide +kernel)

private theorem sortedKey_22144_22272 : BlockTrue sortedKey 22144 22272 :=
  block_of_all sortedKey 22144 128 (by decide +kernel)

private theorem sortedKey_22272_22400 : BlockTrue sortedKey 22272 22400 :=
  block_of_all sortedKey 22272 128 (by decide +kernel)

private theorem sortedKey_22400_22528 : BlockTrue sortedKey 22400 22528 :=
  block_of_all sortedKey 22400 128 (by decide +kernel)

private theorem sortedKey_22528_22656 : BlockTrue sortedKey 22528 22656 :=
  block_of_all sortedKey 22528 128 (by decide +kernel)

private theorem sortedKey_22656_22784 : BlockTrue sortedKey 22656 22784 :=
  block_of_all sortedKey 22656 128 (by decide +kernel)

private theorem sortedKey_22784_22912 : BlockTrue sortedKey 22784 22912 :=
  block_of_all sortedKey 22784 128 (by decide +kernel)

private theorem sortedKey_22912_23040 : BlockTrue sortedKey 22912 23040 :=
  block_of_all sortedKey 22912 128 (by decide +kernel)

private theorem sortedKey_23040_23168 : BlockTrue sortedKey 23040 23168 :=
  block_of_all sortedKey 23040 128 (by decide +kernel)

private theorem sortedKey_23168_23296 : BlockTrue sortedKey 23168 23296 :=
  block_of_all sortedKey 23168 128 (by decide +kernel)

private theorem sortedKey_23296_23424 : BlockTrue sortedKey 23296 23424 :=
  block_of_all sortedKey 23296 128 (by decide +kernel)

private theorem sortedKey_23424_23552 : BlockTrue sortedKey 23424 23552 :=
  block_of_all sortedKey 23424 128 (by decide +kernel)

private theorem sortedKey_23552_23680 : BlockTrue sortedKey 23552 23680 :=
  block_of_all sortedKey 23552 128 (by decide +kernel)

private theorem sortedKey_23680_23808 : BlockTrue sortedKey 23680 23808 :=
  block_of_all sortedKey 23680 128 (by decide +kernel)

private theorem sortedKey_23808_23936 : BlockTrue sortedKey 23808 23936 :=
  block_of_all sortedKey 23808 128 (by decide +kernel)

private theorem sortedKey_23936_24064 : BlockTrue sortedKey 23936 24064 :=
  block_of_all sortedKey 23936 128 (by decide +kernel)

private theorem sortedKey_24064_24192 : BlockTrue sortedKey 24064 24192 :=
  block_of_all sortedKey 24064 128 (by decide +kernel)

private theorem sortedKey_24192_24320 : BlockTrue sortedKey 24192 24320 :=
  block_of_all sortedKey 24192 128 (by decide +kernel)

private theorem sortedKey_24320_24448 : BlockTrue sortedKey 24320 24448 :=
  block_of_all sortedKey 24320 128 (by decide +kernel)

private theorem sortedKey_24448_24576 : BlockTrue sortedKey 24448 24576 :=
  block_of_all sortedKey 24448 128 (by decide +kernel)

private theorem sortedKey_24576_24704 : BlockTrue sortedKey 24576 24704 :=
  block_of_all sortedKey 24576 128 (by decide +kernel)

private theorem sortedKey_24704_24832 : BlockTrue sortedKey 24704 24832 :=
  block_of_all sortedKey 24704 128 (by decide +kernel)

private theorem sortedKey_24832_24960 : BlockTrue sortedKey 24832 24960 :=
  block_of_all sortedKey 24832 128 (by decide +kernel)

private theorem sortedKey_24960_25088 : BlockTrue sortedKey 24960 25088 :=
  block_of_all sortedKey 24960 128 (by decide +kernel)

private theorem sortedKey_25088_25216 : BlockTrue sortedKey 25088 25216 :=
  block_of_all sortedKey 25088 128 (by decide +kernel)

private theorem sortedKey_25216_25344 : BlockTrue sortedKey 25216 25344 :=
  block_of_all sortedKey 25216 128 (by decide +kernel)

private theorem sortedKey_25344_25472 : BlockTrue sortedKey 25344 25472 :=
  block_of_all sortedKey 25344 128 (by decide +kernel)

private theorem sortedKey_25472_25600 : BlockTrue sortedKey 25472 25600 :=
  block_of_all sortedKey 25472 128 (by decide +kernel)

private theorem sortedKey_25600_25728 : BlockTrue sortedKey 25600 25728 :=
  block_of_all sortedKey 25600 128 (by decide +kernel)

private theorem sortedKey_25728_25856 : BlockTrue sortedKey 25728 25856 :=
  block_of_all sortedKey 25728 128 (by decide +kernel)

private theorem sortedKey_25856_25984 : BlockTrue sortedKey 25856 25984 :=
  block_of_all sortedKey 25856 128 (by decide +kernel)

private theorem sortedKey_25984_26112 : BlockTrue sortedKey 25984 26112 :=
  block_of_all sortedKey 25984 128 (by decide +kernel)

private theorem sortedKey_26112_26240 : BlockTrue sortedKey 26112 26240 :=
  block_of_all sortedKey 26112 128 (by decide +kernel)

private theorem sortedKey_26240_26368 : BlockTrue sortedKey 26240 26368 :=
  block_of_all sortedKey 26240 128 (by decide +kernel)

private theorem sortedKey_26368_26496 : BlockTrue sortedKey 26368 26496 :=
  block_of_all sortedKey 26368 128 (by decide +kernel)

private theorem sortedKey_26496_26624 : BlockTrue sortedKey 26496 26624 :=
  block_of_all sortedKey 26496 128 (by decide +kernel)

private theorem sortedKey_26624_26752 : BlockTrue sortedKey 26624 26752 :=
  block_of_all sortedKey 26624 128 (by decide +kernel)

private theorem sortedKey_26752_26880 : BlockTrue sortedKey 26752 26880 :=
  block_of_all sortedKey 26752 128 (by decide +kernel)

private theorem sortedKey_26880_27008 : BlockTrue sortedKey 26880 27008 :=
  block_of_all sortedKey 26880 128 (by decide +kernel)

private theorem sortedKey_27008_27136 : BlockTrue sortedKey 27008 27136 :=
  block_of_all sortedKey 27008 128 (by decide +kernel)

private theorem sortedKey_27136_27264 : BlockTrue sortedKey 27136 27264 :=
  block_of_all sortedKey 27136 128 (by decide +kernel)

private theorem sortedKey_27264_27392 : BlockTrue sortedKey 27264 27392 :=
  block_of_all sortedKey 27264 128 (by decide +kernel)

private theorem sortedKey_27392_27520 : BlockTrue sortedKey 27392 27520 :=
  block_of_all sortedKey 27392 128 (by decide +kernel)

private theorem sortedKey_27520_27648 : BlockTrue sortedKey 27520 27648 :=
  block_of_all sortedKey 27520 128 (by decide +kernel)

private theorem sortedKey_27648_27776 : BlockTrue sortedKey 27648 27776 :=
  block_of_all sortedKey 27648 128 (by decide +kernel)

private theorem sortedKey_27776_27904 : BlockTrue sortedKey 27776 27904 :=
  block_of_all sortedKey 27776 128 (by decide +kernel)

private theorem sortedKey_27904_28032 : BlockTrue sortedKey 27904 28032 :=
  block_of_all sortedKey 27904 128 (by decide +kernel)

private theorem sortedKey_28032_28160 : BlockTrue sortedKey 28032 28160 :=
  block_of_all sortedKey 28032 128 (by decide +kernel)

private theorem sortedKey_28160_28288 : BlockTrue sortedKey 28160 28288 :=
  block_of_all sortedKey 28160 128 (by decide +kernel)

private theorem sortedKey_28288_28416 : BlockTrue sortedKey 28288 28416 :=
  block_of_all sortedKey 28288 128 (by decide +kernel)

private theorem sortedKey_28416_28544 : BlockTrue sortedKey 28416 28544 :=
  block_of_all sortedKey 28416 128 (by decide +kernel)

private theorem sortedKey_28544_28672 : BlockTrue sortedKey 28544 28672 :=
  block_of_all sortedKey 28544 128 (by decide +kernel)

private theorem sortedKey_28672_28800 : BlockTrue sortedKey 28672 28800 :=
  block_of_all sortedKey 28672 128 (by decide +kernel)

private theorem sortedKey_28800_28928 : BlockTrue sortedKey 28800 28928 :=
  block_of_all sortedKey 28800 128 (by decide +kernel)

private theorem sortedKey_28928_29056 : BlockTrue sortedKey 28928 29056 :=
  block_of_all sortedKey 28928 128 (by decide +kernel)

private theorem sortedKey_29056_29184 : BlockTrue sortedKey 29056 29184 :=
  block_of_all sortedKey 29056 128 (by decide +kernel)

private theorem sortedKey_29184_29312 : BlockTrue sortedKey 29184 29312 :=
  block_of_all sortedKey 29184 128 (by decide +kernel)

private theorem sortedKey_29312_29440 : BlockTrue sortedKey 29312 29440 :=
  block_of_all sortedKey 29312 128 (by decide +kernel)

private theorem sortedKey_29440_29568 : BlockTrue sortedKey 29440 29568 :=
  block_of_all sortedKey 29440 128 (by decide +kernel)

private theorem sortedKey_29568_29696 : BlockTrue sortedKey 29568 29696 :=
  block_of_all sortedKey 29568 128 (by decide +kernel)

private theorem sortedKey_29696_29824 : BlockTrue sortedKey 29696 29824 :=
  block_of_all sortedKey 29696 128 (by decide +kernel)

private theorem sortedKey_29824_29952 : BlockTrue sortedKey 29824 29952 :=
  block_of_all sortedKey 29824 128 (by decide +kernel)

private theorem sortedKey_29952_30080 : BlockTrue sortedKey 29952 30080 :=
  block_of_all sortedKey 29952 128 (by decide +kernel)

private theorem sortedKey_30080_30208 : BlockTrue sortedKey 30080 30208 :=
  block_of_all sortedKey 30080 128 (by decide +kernel)

private theorem sortedKey_30208_30336 : BlockTrue sortedKey 30208 30336 :=
  block_of_all sortedKey 30208 128 (by decide +kernel)

private theorem sortedKey_30336_30464 : BlockTrue sortedKey 30336 30464 :=
  block_of_all sortedKey 30336 128 (by decide +kernel)

private theorem sortedKey_30464_30592 : BlockTrue sortedKey 30464 30592 :=
  block_of_all sortedKey 30464 128 (by decide +kernel)

private theorem sortedKey_30592_30720 : BlockTrue sortedKey 30592 30720 :=
  block_of_all sortedKey 30592 128 (by decide +kernel)

private theorem sortedKey_30720_30848 : BlockTrue sortedKey 30720 30848 :=
  block_of_all sortedKey 30720 128 (by decide +kernel)

private theorem sortedKey_30848_30976 : BlockTrue sortedKey 30848 30976 :=
  block_of_all sortedKey 30848 128 (by decide +kernel)

private theorem sortedKey_30976_31104 : BlockTrue sortedKey 30976 31104 :=
  block_of_all sortedKey 30976 128 (by decide +kernel)

private theorem sortedKey_31104_31232 : BlockTrue sortedKey 31104 31232 :=
  block_of_all sortedKey 31104 128 (by decide +kernel)

private theorem sortedKey_31232_31360 : BlockTrue sortedKey 31232 31360 :=
  block_of_all sortedKey 31232 128 (by decide +kernel)

private theorem sortedKey_31360_31488 : BlockTrue sortedKey 31360 31488 :=
  block_of_all sortedKey 31360 128 (by decide +kernel)

private theorem sortedKey_31488_31616 : BlockTrue sortedKey 31488 31616 :=
  block_of_all sortedKey 31488 128 (by decide +kernel)

private theorem sortedKey_31616_31744 : BlockTrue sortedKey 31616 31744 :=
  block_of_all sortedKey 31616 128 (by decide +kernel)

private theorem sortedKey_31744_31872 : BlockTrue sortedKey 31744 31872 :=
  block_of_all sortedKey 31744 128 (by decide +kernel)

private theorem sortedKey_31872_32000 : BlockTrue sortedKey 31872 32000 :=
  block_of_all sortedKey 31872 128 (by decide +kernel)

private theorem sortedKey_32000_32128 : BlockTrue sortedKey 32000 32128 :=
  block_of_all sortedKey 32000 128 (by decide +kernel)

private theorem sortedKey_32128_32256 : BlockTrue sortedKey 32128 32256 :=
  block_of_all sortedKey 32128 128 (by decide +kernel)

private theorem sortedKey_32256_32384 : BlockTrue sortedKey 32256 32384 :=
  block_of_all sortedKey 32256 128 (by decide +kernel)

private theorem sortedKey_32384_32512 : BlockTrue sortedKey 32384 32512 :=
  block_of_all sortedKey 32384 128 (by decide +kernel)

private theorem sortedKey_32512_32640 : BlockTrue sortedKey 32512 32640 :=
  block_of_all sortedKey 32512 128 (by decide +kernel)

private theorem sortedKey_32640_32768 : BlockTrue sortedKey 32640 32768 :=
  block_of_all sortedKey 32640 128 (by decide +kernel)

private theorem sortedKey_32768_32896 : BlockTrue sortedKey 32768 32896 :=
  block_of_all sortedKey 32768 128 (by decide +kernel)

private theorem sortedKey_32896_33024 : BlockTrue sortedKey 32896 33024 :=
  block_of_all sortedKey 32896 128 (by decide +kernel)

private theorem sortedKey_33024_33152 : BlockTrue sortedKey 33024 33152 :=
  block_of_all sortedKey 33024 128 (by decide +kernel)

private theorem sortedKey_33152_33280 : BlockTrue sortedKey 33152 33280 :=
  block_of_all sortedKey 33152 128 (by decide +kernel)

private theorem sortedKey_33280_33408 : BlockTrue sortedKey 33280 33408 :=
  block_of_all sortedKey 33280 128 (by decide +kernel)

private theorem sortedKey_33408_33536 : BlockTrue sortedKey 33408 33536 :=
  block_of_all sortedKey 33408 128 (by decide +kernel)

private theorem sortedKey_33536_33664 : BlockTrue sortedKey 33536 33664 :=
  block_of_all sortedKey 33536 128 (by decide +kernel)

private theorem sortedKey_33664_33792 : BlockTrue sortedKey 33664 33792 :=
  block_of_all sortedKey 33664 128 (by decide +kernel)

private theorem sortedKey_33792_33920 : BlockTrue sortedKey 33792 33920 :=
  block_of_all sortedKey 33792 128 (by decide +kernel)

private theorem sortedKey_33920_34048 : BlockTrue sortedKey 33920 34048 :=
  block_of_all sortedKey 33920 128 (by decide +kernel)

private theorem sortedKey_34048_34176 : BlockTrue sortedKey 34048 34176 :=
  block_of_all sortedKey 34048 128 (by decide +kernel)

private theorem sortedKey_34176_34288 : BlockTrue sortedKey 34176 34288 :=
  block_of_all sortedKey 34176 112 (by decide +kernel)

theorem sortedKey_all : BlockTrue sortedKey 0 34288 :=
  (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_0_128 sortedKey_128_256) (join_blocks sortedKey_256_384 sortedKey_384_512)) (join_blocks (join_blocks sortedKey_512_640 sortedKey_640_768) (join_blocks sortedKey_768_896 sortedKey_896_1024))) (join_blocks (join_blocks (join_blocks sortedKey_1024_1152 sortedKey_1152_1280) (join_blocks sortedKey_1280_1408 sortedKey_1408_1536)) (join_blocks (join_blocks sortedKey_1536_1664 sortedKey_1664_1792) (join_blocks sortedKey_1792_1920 sortedKey_1920_2048)))) (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_2048_2176 sortedKey_2176_2304) (join_blocks sortedKey_2304_2432 sortedKey_2432_2560)) (join_blocks (join_blocks sortedKey_2560_2688 sortedKey_2688_2816) (join_blocks sortedKey_2816_2944 sortedKey_2944_3072))) (join_blocks (join_blocks (join_blocks sortedKey_3072_3200 sortedKey_3200_3328) (join_blocks sortedKey_3328_3456 sortedKey_3456_3584)) (join_blocks (join_blocks sortedKey_3584_3712 sortedKey_3712_3840) (join_blocks sortedKey_3840_3968 sortedKey_3968_4096))))) (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_4096_4224 sortedKey_4224_4352) (join_blocks sortedKey_4352_4480 sortedKey_4480_4608)) (join_blocks (join_blocks sortedKey_4608_4736 sortedKey_4736_4864) (join_blocks sortedKey_4864_4992 sortedKey_4992_5120))) (join_blocks (join_blocks (join_blocks sortedKey_5120_5248 sortedKey_5248_5376) (join_blocks sortedKey_5376_5504 sortedKey_5504_5632)) (join_blocks (join_blocks sortedKey_5632_5760 sortedKey_5760_5888) (join_blocks sortedKey_5888_6016 sortedKey_6016_6144)))) (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_6144_6272 sortedKey_6272_6400) (join_blocks sortedKey_6400_6528 sortedKey_6528_6656)) (join_blocks (join_blocks sortedKey_6656_6784 sortedKey_6784_6912) (join_blocks sortedKey_6912_7040 sortedKey_7040_7168))) (join_blocks (join_blocks (join_blocks sortedKey_7168_7296 sortedKey_7296_7424) (join_blocks sortedKey_7424_7552 sortedKey_7552_7680)) (join_blocks (join_blocks sortedKey_7680_7808 sortedKey_7808_7936) (join_blocks sortedKey_7936_8064 sortedKey_8064_8192)))))) (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_8192_8320 sortedKey_8320_8448) (join_blocks sortedKey_8448_8576 sortedKey_8576_8704)) (join_blocks (join_blocks sortedKey_8704_8832 sortedKey_8832_8960) (join_blocks sortedKey_8960_9088 sortedKey_9088_9216))) (join_blocks (join_blocks (join_blocks sortedKey_9216_9344 sortedKey_9344_9472) (join_blocks sortedKey_9472_9600 sortedKey_9600_9728)) (join_blocks (join_blocks sortedKey_9728_9856 sortedKey_9856_9984) (join_blocks sortedKey_9984_10112 sortedKey_10112_10240)))) (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_10240_10368 sortedKey_10368_10496) (join_blocks sortedKey_10496_10624 sortedKey_10624_10752)) (join_blocks (join_blocks sortedKey_10752_10880 sortedKey_10880_11008) (join_blocks sortedKey_11008_11136 sortedKey_11136_11264))) (join_blocks (join_blocks (join_blocks sortedKey_11264_11392 sortedKey_11392_11520) (join_blocks sortedKey_11520_11648 sortedKey_11648_11776)) (join_blocks (join_blocks sortedKey_11776_11904 sortedKey_11904_12032) (join_blocks sortedKey_12032_12160 sortedKey_12160_12288))))) (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_12288_12416 sortedKey_12416_12544) (join_blocks sortedKey_12544_12672 sortedKey_12672_12800)) (join_blocks (join_blocks sortedKey_12800_12928 sortedKey_12928_13056) (join_blocks sortedKey_13056_13184 sortedKey_13184_13312))) (join_blocks (join_blocks (join_blocks sortedKey_13312_13440 sortedKey_13440_13568) (join_blocks sortedKey_13568_13696 sortedKey_13696_13824)) (join_blocks (join_blocks sortedKey_13824_13952 sortedKey_13952_14080) (join_blocks sortedKey_14080_14208 sortedKey_14208_14336)))) (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_14336_14464 sortedKey_14464_14592) (join_blocks sortedKey_14592_14720 sortedKey_14720_14848)) (join_blocks (join_blocks sortedKey_14848_14976 sortedKey_14976_15104) (join_blocks sortedKey_15104_15232 sortedKey_15232_15360))) (join_blocks (join_blocks (join_blocks sortedKey_15360_15488 sortedKey_15488_15616) (join_blocks sortedKey_15616_15744 sortedKey_15744_15872)) (join_blocks (join_blocks sortedKey_15872_16000 sortedKey_16000_16128) (join_blocks sortedKey_16128_16256 sortedKey_16256_16384))))))) (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_16384_16512 sortedKey_16512_16640) (join_blocks sortedKey_16640_16768 sortedKey_16768_16896)) (join_blocks (join_blocks sortedKey_16896_17024 sortedKey_17024_17152) (join_blocks sortedKey_17152_17280 sortedKey_17280_17408))) (join_blocks (join_blocks (join_blocks sortedKey_17408_17536 sortedKey_17536_17664) (join_blocks sortedKey_17664_17792 sortedKey_17792_17920)) (join_blocks (join_blocks sortedKey_17920_18048 sortedKey_18048_18176) (join_blocks sortedKey_18176_18304 sortedKey_18304_18432)))) (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_18432_18560 sortedKey_18560_18688) (join_blocks sortedKey_18688_18816 sortedKey_18816_18944)) (join_blocks (join_blocks sortedKey_18944_19072 sortedKey_19072_19200) (join_blocks sortedKey_19200_19328 sortedKey_19328_19456))) (join_blocks (join_blocks (join_blocks sortedKey_19456_19584 sortedKey_19584_19712) (join_blocks sortedKey_19712_19840 sortedKey_19840_19968)) (join_blocks (join_blocks sortedKey_19968_20096 sortedKey_20096_20224) (join_blocks sortedKey_20224_20352 sortedKey_20352_20480))))) (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_20480_20608 sortedKey_20608_20736) (join_blocks sortedKey_20736_20864 sortedKey_20864_20992)) (join_blocks (join_blocks sortedKey_20992_21120 sortedKey_21120_21248) (join_blocks sortedKey_21248_21376 sortedKey_21376_21504))) (join_blocks (join_blocks (join_blocks sortedKey_21504_21632 sortedKey_21632_21760) (join_blocks sortedKey_21760_21888 sortedKey_21888_22016)) (join_blocks (join_blocks sortedKey_22016_22144 sortedKey_22144_22272) (join_blocks sortedKey_22272_22400 sortedKey_22400_22528)))) (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_22528_22656 sortedKey_22656_22784) (join_blocks sortedKey_22784_22912 sortedKey_22912_23040)) (join_blocks (join_blocks sortedKey_23040_23168 sortedKey_23168_23296) (join_blocks sortedKey_23296_23424 sortedKey_23424_23552))) (join_blocks (join_blocks (join_blocks sortedKey_23552_23680 sortedKey_23680_23808) (join_blocks sortedKey_23808_23936 sortedKey_23936_24064)) (join_blocks (join_blocks sortedKey_24064_24192 sortedKey_24192_24320) (join_blocks sortedKey_24320_24448 sortedKey_24448_24576)))))) (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_24576_24704 sortedKey_24704_24832) (join_blocks sortedKey_24832_24960 sortedKey_24960_25088)) (join_blocks (join_blocks sortedKey_25088_25216 sortedKey_25216_25344) (join_blocks sortedKey_25344_25472 sortedKey_25472_25600))) (join_blocks (join_blocks (join_blocks sortedKey_25600_25728 sortedKey_25728_25856) (join_blocks sortedKey_25856_25984 sortedKey_25984_26112)) (join_blocks (join_blocks sortedKey_26112_26240 sortedKey_26240_26368) (join_blocks sortedKey_26368_26496 sortedKey_26496_26624)))) (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_26624_26752 sortedKey_26752_26880) (join_blocks sortedKey_26880_27008 sortedKey_27008_27136)) (join_blocks (join_blocks sortedKey_27136_27264 sortedKey_27264_27392) (join_blocks sortedKey_27392_27520 sortedKey_27520_27648))) (join_blocks (join_blocks (join_blocks sortedKey_27648_27776 sortedKey_27776_27904) (join_blocks sortedKey_27904_28032 sortedKey_28032_28160)) (join_blocks (join_blocks sortedKey_28160_28288 sortedKey_28288_28416) (join_blocks sortedKey_28416_28544 sortedKey_28544_28672))))) (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_28672_28800 sortedKey_28800_28928) (join_blocks sortedKey_28928_29056 sortedKey_29056_29184)) (join_blocks (join_blocks sortedKey_29184_29312 sortedKey_29312_29440) (join_blocks sortedKey_29440_29568 sortedKey_29568_29696))) (join_blocks (join_blocks (join_blocks sortedKey_29696_29824 sortedKey_29824_29952) (join_blocks sortedKey_29952_30080 sortedKey_30080_30208)) (join_blocks (join_blocks sortedKey_30208_30336 sortedKey_30336_30464) (join_blocks sortedKey_30464_30592 sortedKey_30592_30720)))) (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_30720_30848 sortedKey_30848_30976) (join_blocks sortedKey_30976_31104 sortedKey_31104_31232)) (join_blocks (join_blocks sortedKey_31232_31360 sortedKey_31360_31488) (join_blocks sortedKey_31488_31616 sortedKey_31616_31744))) (join_blocks (join_blocks (join_blocks sortedKey_31744_31872 sortedKey_31872_32000) (join_blocks sortedKey_32000_32128 sortedKey_32128_32256)) (join_blocks (join_blocks sortedKey_32256_32384 sortedKey_32384_32512) (join_blocks sortedKey_32512_32640 sortedKey_32640_32768)))))))) (join_blocks (join_blocks (join_blocks (join_blocks sortedKey_32768_32896 sortedKey_32896_33024) (join_blocks sortedKey_33024_33152 sortedKey_33152_33280)) (join_blocks (join_blocks sortedKey_33280_33408 sortedKey_33408_33536) (join_blocks sortedKey_33536_33664 sortedKey_33664_33792))) (join_blocks (join_blocks sortedKey_33792_33920 sortedKey_33920_34048) (join_blocks sortedKey_34048_34176 sortedKey_34176_34288))))

private theorem rankStep_0_128 : BlockTrue rankStep 0 128 :=
  block_of_all rankStep 0 128 (by decide +kernel)

private theorem rankStep_128_256 : BlockTrue rankStep 128 256 :=
  block_of_all rankStep 128 128 (by decide +kernel)

private theorem rankStep_256_384 : BlockTrue rankStep 256 384 :=
  block_of_all rankStep 256 128 (by decide +kernel)

private theorem rankStep_384_512 : BlockTrue rankStep 384 512 :=
  block_of_all rankStep 384 128 (by decide +kernel)

private theorem rankStep_512_640 : BlockTrue rankStep 512 640 :=
  block_of_all rankStep 512 128 (by decide +kernel)

private theorem rankStep_640_768 : BlockTrue rankStep 640 768 :=
  block_of_all rankStep 640 128 (by decide +kernel)

private theorem rankStep_768_896 : BlockTrue rankStep 768 896 :=
  block_of_all rankStep 768 128 (by decide +kernel)

private theorem rankStep_896_1024 : BlockTrue rankStep 896 1024 :=
  block_of_all rankStep 896 128 (by decide +kernel)

theorem rankStep_all : BlockTrue rankStep 0 1024 :=
  (join_blocks (join_blocks (join_blocks rankStep_0_128 rankStep_128_256) (join_blocks rankStep_256_384 rankStep_384_512)) (join_blocks (join_blocks rankStep_512_640 rankStep_640_768) (join_blocks rankStep_768_896 rankStep_896_1024)))

end W96H10FieldFull
