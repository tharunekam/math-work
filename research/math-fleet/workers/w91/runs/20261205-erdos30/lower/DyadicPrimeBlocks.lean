import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

/-! An exact kernel count of primes in the dyadic interval (4096,8192]. -/

namespace W91.DyadicPrimeBlocks

private def primeCard (a b : ℕ) : ℕ := ((Finset.Ioc a b).filter Nat.Prime).card

private theorem primeCard_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    primeCard a c = primeCard a b + primeCard b c := by
  have hu : Finset.Ioc a c = Finset.Ioc a b ∪ Finset.Ioc b c := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hd : Disjoint ((Finset.Ioc a b).filter Nat.Prime)
      ((Finset.Ioc b c).filter Nat.Prime) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    exact ((Finset.mem_Ioc.mp (Finset.mem_filter.mp h₂).1).1).not_ge
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp h₁).1).2
  unfold primeCard
  rw [hu, Finset.filter_union, Finset.card_union_of_disjoint hd]

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem count_4096_4160 : primeCard 4096 4160 = 9 := by decide +kernel
private theorem count_4160_4224 : primeCard 4160 4224 = 5 := by decide +kernel
private theorem count_4224_4288 : primeCard 4224 4288 = 10 := by decide +kernel
private theorem count_4288_4352 : primeCard 4288 4352 = 6 := by decide +kernel
private theorem count_4352_4416 : primeCard 4352 4416 = 6 := by decide +kernel
private theorem count_4416_4480 : primeCard 4416 4480 = 7 := by decide +kernel
private theorem count_4480_4544 : primeCard 4480 4544 = 8 := by decide +kernel
private theorem count_4544_4608 : primeCard 4544 4608 = 8 := by decide +kernel
private theorem count_4608_4672 : primeCard 4608 4672 = 8 := by decide +kernel
private theorem count_4672_4736 : primeCard 4672 4736 = 8 := by decide +kernel
private theorem count_4736_4800 : primeCard 4736 4800 = 7 := by decide +kernel
private theorem count_4800_4864 : primeCard 4800 4864 = 5 := by decide +kernel
private theorem count_4864_4928 : primeCard 4864 4928 = 6 := by decide +kernel
private theorem count_4928_4992 : primeCard 4928 4992 = 10 := by decide +kernel
private theorem count_4992_5056 : primeCard 4992 5056 = 9 := by decide +kernel
private theorem count_5056_5120 : primeCard 5056 5120 = 9 := by decide +kernel
private theorem count_5120_5184 : primeCard 5120 5184 = 5 := by decide +kernel
private theorem count_5184_5248 : primeCard 5184 5248 = 7 := by decide +kernel
private theorem count_5248_5312 : primeCard 5248 5312 = 7 := by decide +kernel
private theorem count_5312_5376 : primeCard 5312 5376 = 4 := by decide +kernel
private theorem count_5376_5440 : primeCard 5376 5440 = 10 := by decide +kernel
private theorem count_5440_5504 : primeCard 5440 5504 = 9 := by decide +kernel
private theorem count_5504_5568 : primeCard 5504 5568 = 7 := by decide +kernel
private theorem count_5568_5632 : primeCard 5568 5632 = 5 := by decide +kernel
private theorem count_5632_5696 : primeCard 5632 5696 = 11 := by decide +kernel
private theorem count_5696_5760 : primeCard 5696 5760 = 7 := by decide +kernel
private theorem count_5760_5824 : primeCard 5760 5824 = 7 := by decide +kernel
private theorem count_5824_5888 : primeCard 5824 5888 = 11 := by decide +kernel
private theorem count_5888_5952 : primeCard 5888 5952 = 5 := by decide +kernel
private theorem count_5952_6016 : primeCard 5952 6016 = 5 := by decide +kernel
private theorem count_6016_6080 : primeCard 6016 6080 = 8 := by decide +kernel
private theorem count_6080_6144 : primeCard 6080 6144 = 8 := by decide +kernel
private theorem count_6144_6208 : primeCard 6144 6208 = 6 := by decide +kernel
private theorem count_6208_6272 : primeCard 6208 6272 = 9 := by decide +kernel
private theorem count_6272_6336 : primeCard 6272 6336 = 8 := by decide +kernel
private theorem count_6336_6400 : primeCard 6336 6400 = 10 := by decide +kernel
private theorem count_6400_6464 : primeCard 6400 6464 = 4 := by decide +kernel
private theorem count_6464_6528 : primeCard 6464 6528 = 5 := by decide +kernel
private theorem count_6528_6592 : primeCard 6528 6592 = 9 := by decide +kernel
private theorem count_6592_6656 : primeCard 6592 6656 = 5 := by decide +kernel
private theorem count_6656_6720 : primeCard 6656 6720 = 10 := by decide +kernel
private theorem count_6720_6784 : primeCard 6720 6784 = 6 := by decide +kernel
private theorem count_6784_6848 : primeCard 6784 6848 = 8 := by decide +kernel
private theorem count_6848_6912 : primeCard 6848 6912 = 8 := by decide +kernel
private theorem count_6912_6976 : primeCard 6912 6976 = 7 := by decide +kernel
private theorem count_6976_7040 : primeCard 6976 7040 = 9 := by decide +kernel
private theorem count_7040_7104 : primeCard 7040 7104 = 5 := by decide +kernel
private theorem count_7104_7168 : primeCard 7104 7168 = 6 := by decide +kernel
private theorem count_7168_7232 : primeCard 7168 7232 = 8 := by decide +kernel
private theorem count_7232_7296 : primeCard 7232 7296 = 5 := by decide +kernel
private theorem count_7296_7360 : primeCard 7296 7360 = 8 := by decide +kernel
private theorem count_7360_7424 : primeCard 7360 7424 = 4 := by decide +kernel
private theorem count_7424_7488 : primeCard 7424 7488 = 7 := by decide +kernel
private theorem count_7488_7552 : primeCard 7488 7552 = 10 := by decide +kernel
private theorem count_7552_7616 : primeCard 7552 7616 = 9 := by decide +kernel
private theorem count_7616_7680 : primeCard 7616 7680 = 6 := by decide +kernel
private theorem count_7680_7744 : primeCard 7680 7744 = 9 := by decide +kernel
private theorem count_7744_7808 : primeCard 7744 7808 = 5 := by decide +kernel
private theorem count_7808_7872 : primeCard 7808 7872 = 6 := by decide +kernel
private theorem count_7872_7936 : primeCard 7872 7936 = 9 := by decide +kernel
private theorem count_7936_8000 : primeCard 7936 8000 = 5 := by decide +kernel
private theorem count_8000_8064 : primeCard 8000 8064 = 6 := by decide +kernel
private theorem count_8064_8128 : primeCard 8064 8128 = 9 := by decide +kernel
private theorem count_8128_8192 : primeCard 8128 8192 = 6 := by decide +kernel

private theorem count_4096_4224 : primeCard 4096 4224 = 14 := by
  rw [primeCard_split 4096 4160 4224 (by decide) (by decide), count_4096_4160, count_4160_4224]
private theorem count_4224_4352 : primeCard 4224 4352 = 16 := by
  rw [primeCard_split 4224 4288 4352 (by decide) (by decide), count_4224_4288, count_4288_4352]
private theorem count_4352_4480 : primeCard 4352 4480 = 13 := by
  rw [primeCard_split 4352 4416 4480 (by decide) (by decide), count_4352_4416, count_4416_4480]
private theorem count_4480_4608 : primeCard 4480 4608 = 16 := by
  rw [primeCard_split 4480 4544 4608 (by decide) (by decide), count_4480_4544, count_4544_4608]
private theorem count_4608_4736 : primeCard 4608 4736 = 16 := by
  rw [primeCard_split 4608 4672 4736 (by decide) (by decide), count_4608_4672, count_4672_4736]
private theorem count_4736_4864 : primeCard 4736 4864 = 12 := by
  rw [primeCard_split 4736 4800 4864 (by decide) (by decide), count_4736_4800, count_4800_4864]
private theorem count_4864_4992 : primeCard 4864 4992 = 16 := by
  rw [primeCard_split 4864 4928 4992 (by decide) (by decide), count_4864_4928, count_4928_4992]
private theorem count_4992_5120 : primeCard 4992 5120 = 18 := by
  rw [primeCard_split 4992 5056 5120 (by decide) (by decide), count_4992_5056, count_5056_5120]
private theorem count_5120_5248 : primeCard 5120 5248 = 12 := by
  rw [primeCard_split 5120 5184 5248 (by decide) (by decide), count_5120_5184, count_5184_5248]
private theorem count_5248_5376 : primeCard 5248 5376 = 11 := by
  rw [primeCard_split 5248 5312 5376 (by decide) (by decide), count_5248_5312, count_5312_5376]
private theorem count_5376_5504 : primeCard 5376 5504 = 19 := by
  rw [primeCard_split 5376 5440 5504 (by decide) (by decide), count_5376_5440, count_5440_5504]
private theorem count_5504_5632 : primeCard 5504 5632 = 12 := by
  rw [primeCard_split 5504 5568 5632 (by decide) (by decide), count_5504_5568, count_5568_5632]
private theorem count_5632_5760 : primeCard 5632 5760 = 18 := by
  rw [primeCard_split 5632 5696 5760 (by decide) (by decide), count_5632_5696, count_5696_5760]
private theorem count_5760_5888 : primeCard 5760 5888 = 18 := by
  rw [primeCard_split 5760 5824 5888 (by decide) (by decide), count_5760_5824, count_5824_5888]
private theorem count_5888_6016 : primeCard 5888 6016 = 10 := by
  rw [primeCard_split 5888 5952 6016 (by decide) (by decide), count_5888_5952, count_5952_6016]
private theorem count_6016_6144 : primeCard 6016 6144 = 16 := by
  rw [primeCard_split 6016 6080 6144 (by decide) (by decide), count_6016_6080, count_6080_6144]
private theorem count_6144_6272 : primeCard 6144 6272 = 15 := by
  rw [primeCard_split 6144 6208 6272 (by decide) (by decide), count_6144_6208, count_6208_6272]
private theorem count_6272_6400 : primeCard 6272 6400 = 18 := by
  rw [primeCard_split 6272 6336 6400 (by decide) (by decide), count_6272_6336, count_6336_6400]
private theorem count_6400_6528 : primeCard 6400 6528 = 9 := by
  rw [primeCard_split 6400 6464 6528 (by decide) (by decide), count_6400_6464, count_6464_6528]
private theorem count_6528_6656 : primeCard 6528 6656 = 14 := by
  rw [primeCard_split 6528 6592 6656 (by decide) (by decide), count_6528_6592, count_6592_6656]
private theorem count_6656_6784 : primeCard 6656 6784 = 16 := by
  rw [primeCard_split 6656 6720 6784 (by decide) (by decide), count_6656_6720, count_6720_6784]
private theorem count_6784_6912 : primeCard 6784 6912 = 16 := by
  rw [primeCard_split 6784 6848 6912 (by decide) (by decide), count_6784_6848, count_6848_6912]
private theorem count_6912_7040 : primeCard 6912 7040 = 16 := by
  rw [primeCard_split 6912 6976 7040 (by decide) (by decide), count_6912_6976, count_6976_7040]
private theorem count_7040_7168 : primeCard 7040 7168 = 11 := by
  rw [primeCard_split 7040 7104 7168 (by decide) (by decide), count_7040_7104, count_7104_7168]
private theorem count_7168_7296 : primeCard 7168 7296 = 13 := by
  rw [primeCard_split 7168 7232 7296 (by decide) (by decide), count_7168_7232, count_7232_7296]
private theorem count_7296_7424 : primeCard 7296 7424 = 12 := by
  rw [primeCard_split 7296 7360 7424 (by decide) (by decide), count_7296_7360, count_7360_7424]
private theorem count_7424_7552 : primeCard 7424 7552 = 17 := by
  rw [primeCard_split 7424 7488 7552 (by decide) (by decide), count_7424_7488, count_7488_7552]
private theorem count_7552_7680 : primeCard 7552 7680 = 15 := by
  rw [primeCard_split 7552 7616 7680 (by decide) (by decide), count_7552_7616, count_7616_7680]
private theorem count_7680_7808 : primeCard 7680 7808 = 14 := by
  rw [primeCard_split 7680 7744 7808 (by decide) (by decide), count_7680_7744, count_7744_7808]
private theorem count_7808_7936 : primeCard 7808 7936 = 15 := by
  rw [primeCard_split 7808 7872 7936 (by decide) (by decide), count_7808_7872, count_7872_7936]
private theorem count_7936_8064 : primeCard 7936 8064 = 11 := by
  rw [primeCard_split 7936 8000 8064 (by decide) (by decide), count_7936_8000, count_8000_8064]
private theorem count_8064_8192 : primeCard 8064 8192 = 15 := by
  rw [primeCard_split 8064 8128 8192 (by decide) (by decide), count_8064_8128, count_8128_8192]

private theorem count_4096_4352 : primeCard 4096 4352 = 30 := by
  rw [primeCard_split 4096 4224 4352 (by decide) (by decide), count_4096_4224, count_4224_4352]
private theorem count_4352_4608 : primeCard 4352 4608 = 29 := by
  rw [primeCard_split 4352 4480 4608 (by decide) (by decide), count_4352_4480, count_4480_4608]
private theorem count_4608_4864 : primeCard 4608 4864 = 28 := by
  rw [primeCard_split 4608 4736 4864 (by decide) (by decide), count_4608_4736, count_4736_4864]
private theorem count_4864_5120 : primeCard 4864 5120 = 34 := by
  rw [primeCard_split 4864 4992 5120 (by decide) (by decide), count_4864_4992, count_4992_5120]
private theorem count_5120_5376 : primeCard 5120 5376 = 23 := by
  rw [primeCard_split 5120 5248 5376 (by decide) (by decide), count_5120_5248, count_5248_5376]
private theorem count_5376_5632 : primeCard 5376 5632 = 31 := by
  rw [primeCard_split 5376 5504 5632 (by decide) (by decide), count_5376_5504, count_5504_5632]
private theorem count_5632_5888 : primeCard 5632 5888 = 36 := by
  rw [primeCard_split 5632 5760 5888 (by decide) (by decide), count_5632_5760, count_5760_5888]
private theorem count_5888_6144 : primeCard 5888 6144 = 26 := by
  rw [primeCard_split 5888 6016 6144 (by decide) (by decide), count_5888_6016, count_6016_6144]
private theorem count_6144_6400 : primeCard 6144 6400 = 33 := by
  rw [primeCard_split 6144 6272 6400 (by decide) (by decide), count_6144_6272, count_6272_6400]
private theorem count_6400_6656 : primeCard 6400 6656 = 23 := by
  rw [primeCard_split 6400 6528 6656 (by decide) (by decide), count_6400_6528, count_6528_6656]
private theorem count_6656_6912 : primeCard 6656 6912 = 32 := by
  rw [primeCard_split 6656 6784 6912 (by decide) (by decide), count_6656_6784, count_6784_6912]
private theorem count_6912_7168 : primeCard 6912 7168 = 27 := by
  rw [primeCard_split 6912 7040 7168 (by decide) (by decide), count_6912_7040, count_7040_7168]
private theorem count_7168_7424 : primeCard 7168 7424 = 25 := by
  rw [primeCard_split 7168 7296 7424 (by decide) (by decide), count_7168_7296, count_7296_7424]
private theorem count_7424_7680 : primeCard 7424 7680 = 32 := by
  rw [primeCard_split 7424 7552 7680 (by decide) (by decide), count_7424_7552, count_7552_7680]
private theorem count_7680_7936 : primeCard 7680 7936 = 29 := by
  rw [primeCard_split 7680 7808 7936 (by decide) (by decide), count_7680_7808, count_7808_7936]
private theorem count_7936_8192 : primeCard 7936 8192 = 26 := by
  rw [primeCard_split 7936 8064 8192 (by decide) (by decide), count_7936_8064, count_8064_8192]

private theorem count_4096_4608 : primeCard 4096 4608 = 59 := by
  rw [primeCard_split 4096 4352 4608 (by decide) (by decide), count_4096_4352, count_4352_4608]
private theorem count_4608_5120 : primeCard 4608 5120 = 62 := by
  rw [primeCard_split 4608 4864 5120 (by decide) (by decide), count_4608_4864, count_4864_5120]
private theorem count_5120_5632 : primeCard 5120 5632 = 54 := by
  rw [primeCard_split 5120 5376 5632 (by decide) (by decide), count_5120_5376, count_5376_5632]
private theorem count_5632_6144 : primeCard 5632 6144 = 62 := by
  rw [primeCard_split 5632 5888 6144 (by decide) (by decide), count_5632_5888, count_5888_6144]
private theorem count_6144_6656 : primeCard 6144 6656 = 56 := by
  rw [primeCard_split 6144 6400 6656 (by decide) (by decide), count_6144_6400, count_6400_6656]
private theorem count_6656_7168 : primeCard 6656 7168 = 59 := by
  rw [primeCard_split 6656 6912 7168 (by decide) (by decide), count_6656_6912, count_6912_7168]
private theorem count_7168_7680 : primeCard 7168 7680 = 57 := by
  rw [primeCard_split 7168 7424 7680 (by decide) (by decide), count_7168_7424, count_7424_7680]
private theorem count_7680_8192 : primeCard 7680 8192 = 55 := by
  rw [primeCard_split 7680 7936 8192 (by decide) (by decide), count_7680_7936, count_7936_8192]

private theorem count_4096_5120 : primeCard 4096 5120 = 121 := by
  rw [primeCard_split 4096 4608 5120 (by decide) (by decide), count_4096_4608, count_4608_5120]
private theorem count_5120_6144 : primeCard 5120 6144 = 116 := by
  rw [primeCard_split 5120 5632 6144 (by decide) (by decide), count_5120_5632, count_5632_6144]
private theorem count_6144_7168 : primeCard 6144 7168 = 115 := by
  rw [primeCard_split 6144 6656 7168 (by decide) (by decide), count_6144_6656, count_6656_7168]
private theorem count_7168_8192 : primeCard 7168 8192 = 112 := by
  rw [primeCard_split 7168 7680 8192 (by decide) (by decide), count_7168_7680, count_7680_8192]

private theorem count_4096_6144 : primeCard 4096 6144 = 237 := by
  rw [primeCard_split 4096 5120 6144 (by decide) (by decide), count_4096_5120, count_5120_6144]
private theorem count_6144_8192 : primeCard 6144 8192 = 227 := by
  rw [primeCard_split 6144 7168 8192 (by decide) (by decide), count_6144_7168, count_7168_8192]

private theorem count_4096_8192 : primeCard 4096 8192 = 464 := by
  rw [primeCard_split 4096 6144 8192 (by decide) (by decide), count_4096_6144, count_6144_8192]

theorem count_primes_4096_8192 :
    ((Finset.Ioc 4096 8192).filter Nat.Prime).card = 464 :=
  count_4096_8192

end W91.DyadicPrimeBlocks
