import IrrationalCertificateCore

namespace Erdos132.Seven
open Erdos132.PlanarGram

-- Generated from code-certificates.jsonl. Each identity is checked by
-- linear_combination over the real polynomial ring, with exact rationals.
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem certificate_001101_0000 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-2 : ℝ) / 1)) * hm

theorem certificate_001101_0001 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1) * hg - (((-9 : ℝ) / 1) + ((-8 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^2) * hm

theorem certificate_001101_0002 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hf - (((-1 : ℝ) / 1)) * hm

theorem certificate_001101_0010 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 x = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^2) * hm

theorem certificate_001101_0011 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 x = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) + ((-6 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^2) * hm

theorem certificate_001101_0012 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 x = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf - (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

theorem certificate_001101_0020 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 y = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) * y^1 + ((1 : ℝ) / 5) * x^1 * y^1) * hf + (((-1 : ℝ) / 1) + ((4 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 5) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * y^2 + ((-1 : ℝ) / 5) * x^1 * y^2) * hm

theorem certificate_001101_0021 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 y = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 5) + ((-11 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 5) * x^1 + ((4 : ℝ) / 5) * x^1 * y^1) * hf + (((-22 : ℝ) / 5) + ((11 : ℝ) / 5) * y^1 + ((8 : ℝ) / 5) * x^1 + ((-4 : ℝ) / 5) * x^1 * y^1) * hg - (((2 : ℝ) / 5) + ((-5 : ℝ) / 1) * y^1 + ((7 : ℝ) / 5) * y^2 + ((-33 : ℝ) / 5) * x^1 + ((27 : ℝ) / 5) * x^1 * y^1 + ((-4 : ℝ) / 5) * x^1 * y^2 + ((8 : ℝ) / 5) * x^2 + ((-4 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_0022 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 y = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 y y = 0) :
    (((-2 : ℝ) / 1) * y^1 + ((1 : ℝ) / 1) * y^2 + ((1 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1)) * hg - (((2 : ℝ) / 1) * y^1) * hm

theorem certificate_001101_0100 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 x 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((8 : ℝ) / 1) + ((-3 : ℝ) / 1) * x^1) * hg - (((31 : ℝ) / 1) + ((-15 : ℝ) / 1) * x^1) * hm

theorem certificate_001101_0101 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1)) * hg - (((3 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

theorem certificate_001101_0102 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 x 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf - (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

theorem certificate_001101_0110 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x x = 0) (hg : fourCodeG 1 1 x x 1 x 1 x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-8 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1 + ((4 : ℝ) / 3) * x^2) * hm

theorem certificate_001101_0111 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x x = 0) (hg : fourCodeG 1 1 x x 1 x 1 x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((8 : ℝ) / 1) + ((-3 : ℝ) / 1) * x^1) * hg - (((7 : ℝ) / 1) + ((18 : ℝ) / 1) * x^1 + ((-9 : ℝ) / 1) * x^2) * hm

theorem certificate_001101_0112 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x x = 0) (hg : fourCodeG 1 1 x x 1 x 1 x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf - (((-1 : ℝ) / 1) + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^2) * hm

theorem certificate_001101_0120 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x y = 0) (hg : fourCodeG 1 1 x x 1 x 1 x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-11 : ℝ) / 10) + ((-9 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((7 : ℝ) / 10) * x^1 * y^1) * hf + (((-7 : ℝ) / 5) + ((9 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 10) * x^1 * y^1) * hg - (((-12 : ℝ) / 5) + ((-1 : ℝ) / 1) * y^1 + ((11 : ℝ) / 10) * y^2 + ((9 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1 + ((-7 : ℝ) / 10) * x^1 * y^2) * hm

theorem certificate_001101_0121 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x y = 0) (hg : fourCodeG 1 1 x x 1 x 1 x y x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((1 : ℝ) / 5) * x^1) * hf + (((4 : ℝ) / 5) + ((-1 : ℝ) / 5) * x^1) * hg - (((4 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1 + ((-1 : ℝ) / 5) * x^2) * hm

theorem certificate_001101_0122 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x y = 0) (hg : fourCodeG 1 1 x x 1 x 1 x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-11 : ℝ) / 5) + ((4 : ℝ) / 5) * x^1) * hf + (((11 : ℝ) / 5) + ((-4 : ℝ) / 5) * x^1) * hg - (((6 : ℝ) / 5) + ((22 : ℝ) / 5) * y^1 + ((-8 : ℝ) / 5) * x^1 + ((-8 : ℝ) / 5) * x^1 * y^1) * hm

theorem certificate_001101_0200 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 y 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 1) + ((7 : ℝ) / 5) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hf + (((2 : ℝ) / 1) + ((-7 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hg - (((4 : ℝ) / 1) + ((-31 : ℝ) / 5) * y^1 + ((9 : ℝ) / 5) * y^2 + ((-1 : ℝ) / 1) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hm

theorem certificate_001101_0201 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-22 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((8 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hf + (((7 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 5) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hg - (((1 : ℝ) / 5) + ((-38 : ℝ) / 5) * y^1 + ((21 : ℝ) / 5) * y^2 + ((3 : ℝ) / 1) * x^1 + ((-5 : ℝ) / 1) * x^1 * y^1 + ((-3 : ℝ) / 5) * x^2 + ((7 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_0202 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 1) + ((3 : ℝ) / 5) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hf + (((1 : ℝ) / 1) + ((-3 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hg - (((1 : ℝ) / 1) + ((-9 : ℝ) / 5) * y^1 + ((1 : ℝ) / 5) * y^2 + ((-1 : ℝ) / 1) * x^1 * y^1 + ((2 : ℝ) / 5) * x^1 * y^2) * hm

theorem certificate_001101_0210 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y x = 0) (hg : fourCodeG 1 1 x x 1 x 1 y x 1 = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hf + (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * x^1) * hg - (((-7 : ℝ) / 5) + ((9 : ℝ) / 5) * y^1 + ((-4 : ℝ) / 5) * x^1 + ((3 : ℝ) / 5) * x^2) * hm

theorem certificate_001101_0211 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y x = 0) (hg : fourCodeG 1 1 x x 1 x 1 y x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-22 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((8 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hf + (((7 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 5) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hg - (((2 : ℝ) / 5) + ((-32 : ℝ) / 5) * y^1 + ((21 : ℝ) / 5) * y^2 + ((17 : ℝ) / 5) * x^1 + ((-38 : ℝ) / 5) * x^1 * y^1 + ((-6 : ℝ) / 5) * x^2 + ((14 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_0212 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y x = 0) (hg : fourCodeG 1 1 x x 1 x 1 y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-33 : ℝ) / 10) + ((11 : ℝ) / 10) * y^1 + ((6 : ℝ) / 5) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hf + (((4 : ℝ) / 5) + ((-11 : ℝ) / 10) * y^1 + ((-1 : ℝ) / 5) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hg - (((-1 : ℝ) / 5) + ((-27 : ℝ) / 10) * y^1 + ((-3 : ℝ) / 10) * y^2 + ((4 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 10) * x^1 * y^1 + ((2 : ℝ) / 5) * x^1 * y^2 + ((-1 : ℝ) / 5) * x^2 + ((2 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_0220 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y y = 0) (hg : fourCodeG 1 1 x x 1 x 1 y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 5) + ((-4 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 5) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1) * hf + (((-12 : ℝ) / 5) + ((4 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1) * hg - (((-17 : ℝ) / 5) + ((4 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 * y^1 + ((-1 : ℝ) / 5) * x^1 * y^2) * hm

theorem certificate_001101_0221 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y y = 0) (hg : fourCodeG 1 1 x x 1 x 1 y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-11 : ℝ) / 5) + ((7 : ℝ) / 10) * y^1 + ((4 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 10) * x^1 * y^1) * hf + (((16 : ℝ) / 5) + ((-7 : ℝ) / 10) * y^1 + ((-13 : ℝ) / 10) * x^1 + ((3 : ℝ) / 10) * x^1 * y^1) * hg - (((11 : ℝ) / 5) + ((-7 : ℝ) / 10) * y^1 + ((53 : ℝ) / 10) * x^1 + ((-13 : ℝ) / 5) * x^1 * y^1 + ((3 : ℝ) / 10) * x^1 * y^2 + ((-13 : ℝ) / 10) * x^2 + ((3 : ℝ) / 10) * x^2 * y^1) * hm

theorem certificate_001101_0222 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y y = 0) (hg : fourCodeG 1 1 x x 1 x 1 y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-14 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((6 : ℝ) / 5) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hf + (((9 : ℝ) / 5) + ((-3 : ℝ) / 5) * y^1 + ((-6 : ℝ) / 5) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hg - (((4 : ℝ) / 5) + ((-3 : ℝ) / 5) * y^1 + ((6 : ℝ) / 5) * x^1 + ((-14 : ℝ) / 5) * x^1 * y^1 + ((4 : ℝ) / 5) * x^1 * y^2) * hm

theorem certificate_001101_1000 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x x 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-2 : ℝ) / 1)) * hm

theorem certificate_001101_1001 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x x 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1) * hg - (((-9 : ℝ) / 1) + ((-8 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^2) * hm

theorem certificate_001101_1002 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x x 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 2) + ((1 : ℝ) / 1) * x^1) * hf - (((-1 : ℝ) / 1) + ((-3 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^2) * hm

theorem certificate_001101_1010 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 x = 0) (hg : fourCodeG 1 1 x x 1 x x 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((1 : ℝ) / 5) * x^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 5) * x^1) * hm

theorem certificate_001101_1011 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 x = 0) (hg : fourCodeG 1 1 x x 1 x x 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-11 : ℝ) / 5) + ((4 : ℝ) / 5) * x^1) * hg - (((-1 : ℝ) / 1) + ((-3 : ℝ) / 1) * x^1 + ((4 : ℝ) / 5) * x^2) * hm

theorem certificate_001101_1012 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 x = 0) (hg : fourCodeG 1 1 x x 1 x x 1 x y = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((1 : ℝ) / 5) * x^1) * hg - (((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 5) * x^1 * y^1) * hm

theorem certificate_001101_1020 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 y = 0) (hg : fourCodeG 1 1 x x 1 x x 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 5) + ((-11 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((4 : ℝ) / 5) * x^1 * y^1) * hf + (((-8 : ℝ) / 5) + ((11 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((-4 : ℝ) / 5) * x^1 * y^1) * hg - (((-12 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((7 : ℝ) / 5) * y^2 + ((-1 : ℝ) / 5) * x^1 + ((-21 : ℝ) / 5) * x^1 * y^1 + ((-4 : ℝ) / 5) * x^1 * y^2 + ((6 : ℝ) / 5) * x^2 + ((8 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_1021 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 y = 0) (hg : fourCodeG 1 1 x x 1 x x 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-11 : ℝ) / 5) * y^1 + ((4 : ℝ) / 5) * x^1 * y^1) * hf + (((-3 : ℝ) / 1) + ((11 : ℝ) / 5) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-4 : ℝ) / 5) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-11 : ℝ) / 5) * y^1 + ((7 : ℝ) / 5) * y^2 + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1 + ((-4 : ℝ) / 5) * x^1 * y^2 + ((1 : ℝ) / 1) * x^2 + ((4 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_1022 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 y = 0) (hg : fourCodeG 1 1 x x 1 x x 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((11 : ℝ) / 5) + ((-4 : ℝ) / 5) * x^1) * hf + (((-11 : ℝ) / 5) + ((4 : ℝ) / 5) * x^1) * hg - (((6 : ℝ) / 5) + ((-22 : ℝ) / 5) * y^1 + ((14 : ℝ) / 5) * x^1 + ((8 : ℝ) / 5) * x^1 * y^1 + ((-8 : ℝ) / 5) * x^2) * hm

theorem certificate_001101_1100 (x y : ℝ) (hm : x^2-3*x+1=0) :
    fourCodeF 1 1 x x x 1 = 0 ∧ fourCodeG 1 1 x x 1 x x x 1 1 = 0 := by
  constructor
  · simp only [fourCodeF,residual,ipCode]
    linear_combination (((1 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm
  · simp only [fourCodeG,residual,ipCode]
    linear_combination (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hm

theorem certificate_001101_1101 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x 1 = 0) (hg : fourCodeG 1 1 x x 1 x x x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hg - (((23 : ℝ) / 5) + ((-6 : ℝ) / 5) * x^1) * hm

theorem certificate_001101_1102 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x 1 = 0) (hg : fourCodeG 1 1 x x 1 x x x 1 y = 0) :
    (((-1 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((1 : ℝ) / 5) * x^1) * hg - (((-11 : ℝ) / 5) + ((-1 : ℝ) / 1) * y^1 + ((7 : ℝ) / 5) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1 + ((-1 : ℝ) / 5) * x^2) * hm

theorem certificate_001101_1110 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x x = 0) (hg : fourCodeG 1 1 x x 1 x x x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-2 : ℝ) / 1)) * hm

theorem certificate_001101_1111 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x x = 0) (hg : fourCodeG 1 1 x x 1 x x x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1) * hg - (((-9 : ℝ) / 1) + ((-8 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^2) * hm

theorem certificate_001101_1112 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x x = 0) (hg : fourCodeG 1 1 x x 1 x x x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1) * hf - (((-1 : ℝ) / 1) + ((-11 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^2) * hm

theorem certificate_001101_1120 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x y = 0) (hg : fourCodeG 1 1 x x 1 x x x y 1 = 0) :
    (((-1 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((1 : ℝ) / 5) * x^1) * hf + (((4 : ℝ) / 5) + ((-1 : ℝ) / 5) * x^1) * hg - (((9 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((-2 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1 + ((2 : ℝ) / 5) * x^2) * hm

theorem certificate_001101_1121 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x y = 0) (hg : fourCodeG 1 1 x x 1 x x x y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-18 : ℝ) / 5) + ((-29 : ℝ) / 5) * y^1 + ((7 : ℝ) / 5) * x^1 + ((11 : ℝ) / 5) * x^1 * y^1) * hf + (((-22 : ℝ) / 5) + ((29 : ℝ) / 5) * y^1 + ((8 : ℝ) / 5) * x^1 + ((-11 : ℝ) / 5) * x^1 * y^1) * hg - (((-27 : ℝ) / 5) + ((-3 : ℝ) / 1) * y^1 + ((18 : ℝ) / 5) * y^2 + ((-3 : ℝ) / 5) * x^1 + ((-21 : ℝ) / 5) * x^1 * y^1 + ((-11 : ℝ) / 5) * x^1 * y^2 + ((7 : ℝ) / 5) * x^2 + ((11 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_1122 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x y = 0) (hg : fourCodeG 1 1 x x 1 x x x y y = 0) :
    (((-1 : ℝ) / 1) + ((1 : ℝ) / 1) * y^2 + ((3 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1)) * hg - (((2 : ℝ) / 1) + ((2 : ℝ) / 1) * y^1 + ((-1 : ℝ) / 1) * x^1) * hm

theorem certificate_001101_1200 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y 1 = 0) (hg : fourCodeG 1 1 x x 1 x x y 1 1 = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-1 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hf + (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * x^1) * hg - (((-21 : ℝ) / 5) + ((9 : ℝ) / 5) * y^1 + ((14 : ℝ) / 5) * x^1 + ((-6 : ℝ) / 5) * x^2) * hm

theorem certificate_001101_1201 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y 1 = 0) (hg : fourCodeG 1 1 x x 1 x x y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-29 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((11 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hf + (((14 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((-6 : ℝ) / 5) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hg - (((22 : ℝ) / 5) + ((-52 : ℝ) / 5) * y^1 + ((21 : ℝ) / 5) * y^2 + ((-17 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1 + ((16 : ℝ) / 5) * x^2 + ((-7 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_1202 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y 1 = 0) (hg : fourCodeG 1 1 x x 1 x x y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 1) + ((7 : ℝ) / 5) * y^1 + ((2 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hf + (((2 : ℝ) / 1) + ((-7 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hg - (((2 : ℝ) / 1) + ((-11 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 5) * y^2 + ((-6 : ℝ) / 1) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1 + ((3 : ℝ) / 5) * x^1 * y^2 + ((4 : ℝ) / 1) * x^2 + ((-6 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_1210 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y x = 0) (hg : fourCodeG 1 1 x x 1 x x y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((29 : ℝ) / 10) + ((-11 : ℝ) / 10) * y^1 + ((-11 : ℝ) / 10) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hf + (((-19 : ℝ) / 10) + ((11 : ℝ) / 10) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hg - (((-29 : ℝ) / 10) + ((49 : ℝ) / 10) * y^1 + ((-6 : ℝ) / 5) * y^2 + ((12 : ℝ) / 5) * x^1 + ((-11 : ℝ) / 10) * x^1 * y^1 + ((-11 : ℝ) / 10) * x^2 + ((2 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_1211 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y x = 0) (hg : fourCodeG 1 1 x x 1 x x y x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-76 : ℝ) / 5) + ((47 : ℝ) / 5) * y^1 + ((29 : ℝ) / 5) * x^1 + ((-18 : ℝ) / 5) * x^1 * y^1) * hf + (((36 : ℝ) / 5) + ((-47 : ℝ) / 5) * y^1 + ((-14 : ℝ) / 5) * x^1 + ((18 : ℝ) / 5) * x^1 * y^1) * hg - (((31 : ℝ) / 5) + ((-119 : ℝ) / 5) * y^1 + ((54 : ℝ) / 5) * y^2 + ((3 : ℝ) / 5) * x^1 + ((-36 : ℝ) / 5) * x^1 * y^1 + ((3 : ℝ) / 1) * x^2) * hm

theorem certificate_001101_1212 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y x = 0) (hg : fourCodeG 1 1 x x 1 x x y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-54 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((21 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hf + (((14 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((-6 : ℝ) / 5) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hg - (((9 : ℝ) / 5) + ((-46 : ℝ) / 5) * y^1 + ((-4 : ℝ) / 5) * y^2 + ((-33 : ℝ) / 5) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1 + ((7 : ℝ) / 5) * x^1 * y^2 + ((21 : ℝ) / 5) * x^2 + ((-7 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_1220 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y y = 0) (hg : fourCodeG 1 1 x x 1 x x y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 5) + ((-11 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((4 : ℝ) / 5) * x^1 * y^1) * hf + (((-8 : ℝ) / 5) + ((11 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((-4 : ℝ) / 5) * x^1 * y^1) * hg - (((-13 : ℝ) / 5) + ((11 : ℝ) / 5) * y^1 + ((4 : ℝ) / 5) * x^1 + ((-26 : ℝ) / 5) * x^1 * y^1 + ((-4 : ℝ) / 5) * x^1 * y^2 + ((6 : ℝ) / 5) * x^2 + ((8 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_1221 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y y = 0) (hg : fourCodeG 1 1 x x 1 x x y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((29 : ℝ) / 5) + ((-29 : ℝ) / 5) * y^1 + ((-11 : ℝ) / 5) * x^1 + ((11 : ℝ) / 5) * x^1 * y^1) * hf + (((-69 : ℝ) / 5) + ((29 : ℝ) / 5) * y^1 + ((26 : ℝ) / 5) * x^1 + ((-11 : ℝ) / 5) * x^1 * y^1) * hg - (((-74 : ℝ) / 5) + ((29 : ℝ) / 5) * y^1 + ((-29 : ℝ) / 5) * x^1 + ((-11 : ℝ) / 5) * x^1 * y^2 + ((4 : ℝ) / 5) * x^2 + ((11 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_1222 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y y = 0) (hg : fourCodeG 1 1 x x 1 x x y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-83 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((32 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hf + (((43 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((-17 : ℝ) / 5) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hg - (((38 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((-72 : ℝ) / 5) * x^1 + ((-42 : ℝ) / 5) * x^1 * y^1 + ((14 : ℝ) / 5) * x^1 * y^2 + ((64 : ℝ) / 5) * x^2 + ((-14 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_2000 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x y 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((2 : ℝ) / 5) + ((-3 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 5) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hf + (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hg - (((-12 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((9 : ℝ) / 5) * x^1 + ((-12 : ℝ) / 5) * x^1 * y^1 + ((4 : ℝ) / 5) * x^1 * y^2) * hm

theorem certificate_001101_2001 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x y 1 1 x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * x^1) * hf + (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hg - (((7 : ℝ) / 5) + ((-1 : ℝ) / 1) * y^1 + ((4 : ℝ) / 5) * x^1 + ((6 : ℝ) / 5) * x^1 * y^1 + ((-3 : ℝ) / 5) * x^2) * hm

theorem certificate_001101_2002 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x y 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-16 : ℝ) / 5) + ((4 : ℝ) / 5) * y^1 + ((4 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1) * hf + (((11 : ℝ) / 5) + ((-4 : ℝ) / 5) * y^1 + ((-4 : ℝ) / 5) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1) * hg - (((6 : ℝ) / 5) + ((-4 : ℝ) / 5) * y^1 + ((-8 : ℝ) / 5) * x^1 + ((6 : ℝ) / 5) * x^1 * y^1 + ((-1 : ℝ) / 5) * x^1 * y^2) * hm

theorem certificate_001101_2010 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 x = 0) (hg : fourCodeG 1 1 x x 1 x y 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hf + (((-7 : ℝ) / 5) + ((7 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hg - (((-13 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((7 : ℝ) / 5) * x^1 + ((-8 : ℝ) / 5) * x^1 * y^1 + ((6 : ℝ) / 5) * x^1 * y^2 + ((3 : ℝ) / 5) * x^2 + ((-3 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_2011 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 x = 0) (hg : fourCodeG 1 1 x x 1 x y 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 5) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hf + (((-14 : ℝ) / 5) + ((7 : ℝ) / 5) * y^1 + ((6 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hg - (((-6 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((-17 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1 + ((6 : ℝ) / 5) * x^1 * y^2 + ((12 : ℝ) / 5) * x^2 + ((-6 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_2012 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 x = 0) (hg : fourCodeG 1 1 x x 1 x y 1 x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 2) + ((-7 : ℝ) / 10) * y^1 + ((-3 : ℝ) / 2) * x^1 + ((3 : ℝ) / 10) * x^1 * y^1) * hf + (((-5 : ℝ) / 2) + ((7 : ℝ) / 10) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 10) * x^1 * y^1) * hg - (((5 : ℝ) / 2) + ((-7 : ℝ) / 10) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((-9 : ℝ) / 10) * x^1 * y^1 + ((3 : ℝ) / 10) * x^1 * y^2 + ((1 : ℝ) / 1) * x^2 + ((-3 : ℝ) / 10) * x^2 * y^1) * hm

theorem certificate_001101_2020 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 y = 0) (hg : fourCodeG 1 1 x x 1 x y 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 5) + ((-3 : ℝ) / 5) * y^1 + ((-4 : ℝ) / 5) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hf + (((-6 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((4 : ℝ) / 5) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hg - (((-4 : ℝ) / 5) + ((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 5) * y^2 + ((8 : ℝ) / 5) * x^1 + ((-8 : ℝ) / 5) * x^1 * y^1 + ((2 : ℝ) / 5) * x^1 * y^2) * hm

theorem certificate_001101_2021 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 y = 0) (hg : fourCodeG 1 1 x x 1 x y 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 10) + ((-11 : ℝ) / 10) * y^1 + ((1 : ℝ) / 10) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hf + (((-13 : ℝ) / 5) + ((11 : ℝ) / 10) * y^1 + ((9 : ℝ) / 10) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hg - (((-9 : ℝ) / 10) + ((-13 : ℝ) / 10) * y^1 + ((-3 : ℝ) / 10) * y^2 + ((-13 : ℝ) / 5) * x^1 + ((6 : ℝ) / 5) * x^1 * y^1 + ((2 : ℝ) / 5) * x^1 * y^2 + ((9 : ℝ) / 10) * x^2 + ((-2 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_2022 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 y = 0) (hg : fourCodeG 1 1 x x 1 x y 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((9 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((-6 : ℝ) / 5) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hf + (((-14 : ℝ) / 5) + ((7 : ℝ) / 5) * y^1 + ((6 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hg - (((4 : ℝ) / 5) + ((-5 : ℝ) / 1) * y^1 + ((9 : ℝ) / 5) * y^2 + ((6 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hm

theorem certificate_001101_2100 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x 1 = 0) (hg : fourCodeG 1 1 x x 1 x y x 1 1 = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-1 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * x^1) * hf + (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hg - (((21 : ℝ) / 5) + ((-1 : ℝ) / 1) * y^1 + ((-18 : ℝ) / 5) * x^1 + ((6 : ℝ) / 5) * x^1 * y^1) * hm

theorem certificate_001101_2101 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x 1 = 0) (hg : fourCodeG 1 1 x x 1 x y x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 2) + ((2 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 10) * x^1 * y^1) * hf + (((3 : ℝ) / 2) + ((-2 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 10) * x^1 * y^1) * hg - (((9 : ℝ) / 2) + ((-6 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1 + ((-1 : ℝ) / 5) * x^1 * y^2 + ((-1 : ℝ) / 2) * x^2 + ((1 : ℝ) / 10) * x^2 * y^1) * hm

theorem certificate_001101_2102 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x 1 = 0) (hg : fourCodeG 1 1 x x 1 x y x 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-26 : ℝ) / 5) + ((11 : ℝ) / 5) * y^1 + ((9 : ℝ) / 5) * x^1 + ((-4 : ℝ) / 5) * x^1 * y^1) * hf + (((11 : ℝ) / 5) + ((-11 : ℝ) / 5) * y^1 + ((-4 : ℝ) / 5) * x^1 + ((4 : ℝ) / 5) * x^1 * y^1) * hg - (((13 : ℝ) / 5) + ((-33 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((24 : ℝ) / 5) * x^1 * y^1 + ((-4 : ℝ) / 5) * x^1 * y^2) * hm

theorem certificate_001101_2110 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x x = 0) (hg : fourCodeG 1 1 x x 1 x y x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hf + (((-7 : ℝ) / 5) + ((7 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hg - (((-12 : ℝ) / 5) + ((7 : ℝ) / 5) * y^1 + ((1 : ℝ) / 5) * x^1 + ((-22 : ℝ) / 5) * x^1 * y^1 + ((6 : ℝ) / 5) * x^1 * y^2 + ((8 : ℝ) / 5) * x^2 + ((-3 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_2111 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x x = 0) (hg : fourCodeG 1 1 x x 1 x y x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((1 : ℝ) / 5) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hf + (((-36 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((14 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hg - (((-41 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((-41 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 1) * x^1 * y^1 + ((14 : ℝ) / 5) * x^1 * y^2 + ((43 : ℝ) / 5) * x^2 + ((-14 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_2112 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x x = 0) (hg : fourCodeG 1 1 x x 1 x y x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-98 : ℝ) / 5) + ((29 : ℝ) / 5) * y^1 + ((37 : ℝ) / 5) * x^1 + ((-11 : ℝ) / 5) * x^1 * y^1) * hf + (((58 : ℝ) / 5) + ((-29 : ℝ) / 5) * y^1 + ((-22 : ℝ) / 5) * x^1 + ((11 : ℝ) / 5) * x^1 * y^1) * hg - (((53 : ℝ) / 5) + ((-29 : ℝ) / 5) * y^1 + ((-77 : ℝ) / 5) * x^1 + ((33 : ℝ) / 5) * x^1 * y^1 + ((-11 : ℝ) / 5) * x^1 * y^2 + ((-7 : ℝ) / 5) * x^2 + ((11 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_2120 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x y = 0) (hg : fourCodeG 1 1 x x 1 x y x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hf + (((-7 : ℝ) / 5) + ((7 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hg - (((-12 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 5) * y^2 + ((3 : ℝ) / 1) * x^1 + ((-13 : ℝ) / 5) * x^1 * y^1 + ((3 : ℝ) / 5) * x^1 * y^2) * hm

theorem certificate_001101_2121 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x y = 0) (hg : fourCodeG 1 1 x x 1 x y x y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 1) + ((-18 : ℝ) / 5) * y^1 + ((1 : ℝ) / 1) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hf + (((-5 : ℝ) / 1) + ((18 : ℝ) / 5) * y^1 + ((2 : ℝ) / 1) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hg - (((-6 : ℝ) / 1) + ((-32 : ℝ) / 5) * y^1 + ((-4 : ℝ) / 5) * y^2 + ((1 : ℝ) / 1) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1 + ((7 : ℝ) / 5) * x^1 * y^2 + ((2 : ℝ) / 1) * x^2 + ((-7 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_2122 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x y = 0) (hg : fourCodeG 1 1 x x 1 x y x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((5 : ℝ) / 1) + ((-47 : ℝ) / 5) * y^1 + ((-2 : ℝ) / 1) * x^1 + ((18 : ℝ) / 5) * x^1 * y^1) * hf + (((-13 : ℝ) / 1) + ((47 : ℝ) / 5) * y^1 + ((5 : ℝ) / 1) * x^1 + ((-18 : ℝ) / 5) * x^1 * y^1) * hg - (((-14 : ℝ) / 1) + ((-83 : ℝ) / 5) * y^1 + ((54 : ℝ) / 5) * y^2 + ((20 : ℝ) / 1) * x^1 + ((-57 : ℝ) / 5) * x^1 * y^1) * hm

theorem certificate_001101_2200 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y 1 = 0) (hg : fourCodeG 1 1 x x 1 x y y 1 1 = 0) :
    (((1 : ℝ) / 1) + ((-3 : ℝ) / 1) * y^1 + ((1 : ℝ) / 1) * y^2) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1)) * hg - (((3 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1) * hm

theorem certificate_001101_2201 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y 1 = 0) (hg : fourCodeG 1 1 x x 1 x y y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * x^1) * hf + (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hg - (((16 : ℝ) / 5) + ((-14 : ℝ) / 5) * y^1 + ((4 : ℝ) / 5) * x^1 + ((6 : ℝ) / 5) * x^1 * y^1 + ((-3 : ℝ) / 5) * x^2) * hm

theorem certificate_001101_2202 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y 1 = 0) (hg : fourCodeG 1 1 x x 1 x y y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-13 : ℝ) / 5) + ((4 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1) * hf + (((8 : ℝ) / 5) + ((-4 : ℝ) / 5) * y^1 + ((-2 : ℝ) / 5) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1) * hg - (((14 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * y^2 + ((-4 : ℝ) / 5) * x^1 + ((4 : ℝ) / 5) * x^1 * y^1 + ((-1 : ℝ) / 5) * x^1 * y^2) * hm

theorem certificate_001101_2210 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y x = 0) (hg : fourCodeG 1 1 x x 1 x y y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hf + (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * x^1) * hg - (((-12 : ℝ) / 5) + ((14 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((-6 : ℝ) / 5) * x^1 * y^1 + ((3 : ℝ) / 5) * x^2) * hm

theorem certificate_001101_2211 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y x = 0) (hg : fourCodeG 1 1 x x 1 x y y x x = 0) :
    (((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 1) * y^2 + ((1 : ℝ) / 1) * x^1 + ((-2 : ℝ) / 1) * x^1 * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1)) * hg - (((1 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1) * hm

theorem certificate_001101_2212 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y x = 0) (hg : fourCodeG 1 1 x x 1 x y y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-16 : ℝ) / 1) + ((29 : ℝ) / 5) * y^1 + ((6 : ℝ) / 1) * x^1 + ((-11 : ℝ) / 5) * x^1 * y^1) * hf + (((8 : ℝ) / 1) + ((-29 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((11 : ℝ) / 5) * x^1 * y^1) * hg - (((7 : ℝ) / 1) + ((-109 : ℝ) / 5) * y^1 + ((18 : ℝ) / 5) * y^2 + ((2 : ℝ) / 1) * x^1 + ((23 : ℝ) / 5) * x^1 * y^1 + ((-11 : ℝ) / 5) * x^1 * y^2 + ((-3 : ℝ) / 1) * x^2 + ((11 : ℝ) / 5) * x^2 * y^1) * hm

theorem certificate_001101_2220 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y y = 0) (hg : fourCodeG 1 1 x x 1 x y y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-2 : ℝ) / 1)) * hm

theorem certificate_001101_2221 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y y = 0) (hg : fourCodeG 1 1 x x 1 x y y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1) * hg - (((-9 : ℝ) / 1) + ((-8 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^2) * hm

theorem certificate_001101_2222 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y y = 0) (hg : fourCodeG 1 1 x x 1 x y y y y = 0) :
    (((-1 : ℝ) / 5) + ((1 : ℝ) / 1) * y^1 + ((-1 : ℝ) / 5) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((1 : ℝ) / 5) * x^1) * hg - (((-3 : ℝ) / 5) + ((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 5) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1) * hm

/-- Complete code restrictions, obtained by the 81 polynomial certificates. -/
theorem code_table_001101 (x y d0 d1 d2 d3 : ℝ)
    (hm : x^2-3*x+1=0) (hx : 2<x) (hy : x<y)
    (h0 : d0=1 ∨ d0=x ∨ d0=y) (h1 : d1=1 ∨ d1=x ∨ d1=y)
    (h2 : d2=1 ∨ d2=x ∨ d2=y) (h3 : d3=1 ∨ d3=x ∨ d3=y)
    (hf : fourCodeF 1 1 x d0 d1 d2=0) (hg : fourCodeG 1 1 x x 1 x d0 d1 d2 d3=0) :
    ((d0=x ∧ d1=x ∧ d2=1 ∧ d3=1) ∨
     (d0=1 ∧ d1=1 ∧ d2=y ∧ d3=y ∧ y^2-(2+x)*y+x=0) ∨
     (d0=x ∧ d1=x ∧ d2=y ∧ d3=y ∧ y=3*x-1) ∨
     (d0=y ∧ d1=y ∧ d2=x ∧ d3=x ∧ y^2-(1+2*x)*y+x=0)) := by
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    subst d0 <;> subst d1 <;> subst d2 <;> subst d3
  · have h := certificate_001101_0000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0022 x y hm hf hg
    have hval : y^2-(2+x)*y+x=0 := by linear_combination h
    exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,hval⟩)
  · have h := certificate_001101_0100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · exact Or.inl ⟨rfl,rfl,rfl,rfl⟩
  · have h := certificate_001101_1101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1122 x y hm hf hg
    have hp : (y-1)*(y-3*x+1)=0 := by linear_combination h
    have hh := (mul_eq_zero.mp hp).resolve_left (by linarith only [hx,hy])
    have hval : y=3*x-1 := by linarith only [hh]
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,hval⟩))
  · have h := certificate_001101_1200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2200 x y hm hf hg
    have hp : (y-x)*(y+x-3)=0 := by linear_combination h - hm
    exfalso
    exact (mul_ne_zero (by linarith only [hy]) (by linarith only [hx,hy])) hp
  · have h := certificate_001101_2201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2211 x y hm hf hg
    have hval : y^2-(1+2*x)*y+x=0 := by linear_combination h
    exact Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl,hval⟩)))
  · have h := certificate_001101_2212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]

end Erdos132.Seven
#print axioms Erdos132.Seven.certificate_001101_0000
#print axioms Erdos132.Seven.certificate_001101_0001
#print axioms Erdos132.Seven.certificate_001101_0002
#print axioms Erdos132.Seven.certificate_001101_0010
#print axioms Erdos132.Seven.certificate_001101_0011
#print axioms Erdos132.Seven.certificate_001101_0012
#print axioms Erdos132.Seven.certificate_001101_0020
#print axioms Erdos132.Seven.certificate_001101_0021
#print axioms Erdos132.Seven.certificate_001101_0022
#print axioms Erdos132.Seven.certificate_001101_0100
#print axioms Erdos132.Seven.certificate_001101_0101
#print axioms Erdos132.Seven.certificate_001101_0102
#print axioms Erdos132.Seven.certificate_001101_0110
#print axioms Erdos132.Seven.certificate_001101_0111
#print axioms Erdos132.Seven.certificate_001101_0112
#print axioms Erdos132.Seven.certificate_001101_0120
#print axioms Erdos132.Seven.certificate_001101_0121
#print axioms Erdos132.Seven.certificate_001101_0122
#print axioms Erdos132.Seven.certificate_001101_0200
#print axioms Erdos132.Seven.certificate_001101_0201
#print axioms Erdos132.Seven.certificate_001101_0202
#print axioms Erdos132.Seven.certificate_001101_0210
#print axioms Erdos132.Seven.certificate_001101_0211
#print axioms Erdos132.Seven.certificate_001101_0212
#print axioms Erdos132.Seven.certificate_001101_0220
#print axioms Erdos132.Seven.certificate_001101_0221
#print axioms Erdos132.Seven.certificate_001101_0222
#print axioms Erdos132.Seven.certificate_001101_1000
#print axioms Erdos132.Seven.certificate_001101_1001
#print axioms Erdos132.Seven.certificate_001101_1002
#print axioms Erdos132.Seven.certificate_001101_1010
#print axioms Erdos132.Seven.certificate_001101_1011
#print axioms Erdos132.Seven.certificate_001101_1012
#print axioms Erdos132.Seven.certificate_001101_1020
#print axioms Erdos132.Seven.certificate_001101_1021
#print axioms Erdos132.Seven.certificate_001101_1022
#print axioms Erdos132.Seven.certificate_001101_1100
#print axioms Erdos132.Seven.certificate_001101_1101
#print axioms Erdos132.Seven.certificate_001101_1102
#print axioms Erdos132.Seven.certificate_001101_1110
#print axioms Erdos132.Seven.certificate_001101_1111
#print axioms Erdos132.Seven.certificate_001101_1112
#print axioms Erdos132.Seven.certificate_001101_1120
#print axioms Erdos132.Seven.certificate_001101_1121
#print axioms Erdos132.Seven.certificate_001101_1122
#print axioms Erdos132.Seven.certificate_001101_1200
#print axioms Erdos132.Seven.certificate_001101_1201
#print axioms Erdos132.Seven.certificate_001101_1202
#print axioms Erdos132.Seven.certificate_001101_1210
#print axioms Erdos132.Seven.certificate_001101_1211
#print axioms Erdos132.Seven.certificate_001101_1212
#print axioms Erdos132.Seven.certificate_001101_1220
#print axioms Erdos132.Seven.certificate_001101_1221
#print axioms Erdos132.Seven.certificate_001101_1222
#print axioms Erdos132.Seven.certificate_001101_2000
#print axioms Erdos132.Seven.certificate_001101_2001
#print axioms Erdos132.Seven.certificate_001101_2002
#print axioms Erdos132.Seven.certificate_001101_2010
#print axioms Erdos132.Seven.certificate_001101_2011
#print axioms Erdos132.Seven.certificate_001101_2012
#print axioms Erdos132.Seven.certificate_001101_2020
#print axioms Erdos132.Seven.certificate_001101_2021
#print axioms Erdos132.Seven.certificate_001101_2022
#print axioms Erdos132.Seven.certificate_001101_2100
#print axioms Erdos132.Seven.certificate_001101_2101
#print axioms Erdos132.Seven.certificate_001101_2102
#print axioms Erdos132.Seven.certificate_001101_2110
#print axioms Erdos132.Seven.certificate_001101_2111
#print axioms Erdos132.Seven.certificate_001101_2112
#print axioms Erdos132.Seven.certificate_001101_2120
#print axioms Erdos132.Seven.certificate_001101_2121
#print axioms Erdos132.Seven.certificate_001101_2122
#print axioms Erdos132.Seven.certificate_001101_2200
#print axioms Erdos132.Seven.certificate_001101_2201
#print axioms Erdos132.Seven.certificate_001101_2202
#print axioms Erdos132.Seven.certificate_001101_2210
#print axioms Erdos132.Seven.certificate_001101_2211
#print axioms Erdos132.Seven.certificate_001101_2212
#print axioms Erdos132.Seven.certificate_001101_2220
#print axioms Erdos132.Seven.certificate_001101_2221
#print axioms Erdos132.Seven.certificate_001101_2222
#print axioms Erdos132.Seven.code_table_001101
