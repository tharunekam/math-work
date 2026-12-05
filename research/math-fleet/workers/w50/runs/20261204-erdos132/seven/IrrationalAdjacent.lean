import IrrationalCertificateCore

namespace Erdos132.Seven
open Erdos132.PlanarGram

-- Generated from code-certificates.jsonl. Each identity is checked by
-- linear_combination over the real polynomial ring, with exact rationals.
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem certificate_000011_0000 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hg - (((-1 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hm

theorem certificate_000011_0001 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-5 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

theorem certificate_000011_0002 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 2)) * hf

theorem certificate_000011_0010 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 x = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hg - (((-1 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hm

theorem certificate_000011_0011 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 x = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-5 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

theorem certificate_000011_0012 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 x = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * x^1) * hf - (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^1) * hm

theorem certificate_000011_0020 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 y = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * x^1 * y^1) * hf + (((-1 : ℝ) / 2) + ((5 : ℝ) / 18) * y^1 + ((1 : ℝ) / 6) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hg - (((-1 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * y^2 + ((1 : ℝ) / 6) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hm

theorem certificate_000011_0021 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 y = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 y x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hf + (((2 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((2 : ℝ) / 3) + ((1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_0022 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 y = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 1) + ((5 : ℝ) / 9) * y^1 + ((1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hf + (((4 : ℝ) / 3) + ((-5 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hg - (((1 : ℝ) / 3) + ((1 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hm

theorem certificate_000011_0100 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 x 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hg - (((-1 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hm

theorem certificate_000011_0101 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-5 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

theorem certificate_000011_0102 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 x 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * x^1) * hf - (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^1) * hm

theorem certificate_000011_0110 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x x = 0) (hg : fourCodeG 1 1 1 1 x x 1 x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 3)) * hg

theorem certificate_000011_0111 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x x = 0) (hg : fourCodeG 1 1 1 1 x x 1 x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hg - (((-1 : ℝ) / 1)) * hm

theorem certificate_000011_0112 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x x = 0) (hg : fourCodeG 1 1 1 1 x x 1 x x y = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 3)) * hg

theorem certificate_000011_0120 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x y = 0) (hg : fourCodeG 1 1 1 1 x x 1 x y 1 = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hf + (((2 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * y^1) * hm

theorem certificate_000011_0121 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x y = 0) (hg : fourCodeG 1 1 1 1 x x 1 x y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 9) + ((-19 : ℝ) / 18) * y^1 + ((1 : ℝ) / 9) * x^1 + ((5 : ℝ) / 18) * x^1 * y^1) * hf + (((-29 : ℝ) / 18) + ((19 : ℝ) / 18) * y^1 + ((7 : ℝ) / 18) * x^1 + ((-5 : ℝ) / 18) * x^1 * y^1) * hg - (((-11 : ℝ) / 9) + ((-11 : ℝ) / 18) * y^1 + ((5 : ℝ) / 18) * y^2 + ((1 : ℝ) / 2) * x^1) * hm

theorem certificate_000011_0122 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x y = 0) (hg : fourCodeG 1 1 1 1 x x 1 x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((19 : ℝ) / 9) + ((-5 : ℝ) / 9) * y^1 + ((-2 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hf + (((-13 : ℝ) / 9) + ((5 : ℝ) / 9) * y^1 + ((2 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hg - (((10 : ℝ) / 9) + ((-4 : ℝ) / 9) * y^1 + ((1 : ℝ) / 9) * y^2) * hm

theorem certificate_000011_0200 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 y 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * x^1 * y^1) * hf + (((-1 : ℝ) / 2) + ((5 : ℝ) / 18) * y^1 + ((1 : ℝ) / 6) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hg - (((-1 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * y^2 + ((1 : ℝ) / 6) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hm

theorem certificate_000011_0201 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 y 1 x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hf + (((2 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((2 : ℝ) / 3) + ((1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_0202 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 1) + ((5 : ℝ) / 9) * y^1 + ((1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hf + (((4 : ℝ) / 3) + ((-5 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hg - (((1 : ℝ) / 3) + ((1 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hm

theorem certificate_000011_0210 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y x = 0) (hg : fourCodeG 1 1 1 1 x x 1 y x 1 = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hf + (((2 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * y^1) * hm

theorem certificate_000011_0211 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y x = 0) (hg : fourCodeG 1 1 1 1 x x 1 y x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 9) + ((-19 : ℝ) / 18) * y^1 + ((1 : ℝ) / 9) * x^1 + ((5 : ℝ) / 18) * x^1 * y^1) * hf + (((-29 : ℝ) / 18) + ((19 : ℝ) / 18) * y^1 + ((7 : ℝ) / 18) * x^1 + ((-5 : ℝ) / 18) * x^1 * y^1) * hg - (((-11 : ℝ) / 9) + ((-11 : ℝ) / 18) * y^1 + ((5 : ℝ) / 18) * y^2 + ((1 : ℝ) / 2) * x^1) * hm

theorem certificate_000011_0212 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y x = 0) (hg : fourCodeG 1 1 1 1 x x 1 y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((19 : ℝ) / 9) + ((-5 : ℝ) / 9) * y^1 + ((-2 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hf + (((-13 : ℝ) / 9) + ((5 : ℝ) / 9) * y^1 + ((2 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hg - (((10 : ℝ) / 9) + ((-4 : ℝ) / 9) * y^1 + ((1 : ℝ) / 9) * y^2) * hm

theorem certificate_000011_0220 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y y = 0) (hg : fourCodeG 1 1 1 1 x x 1 y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 27) + ((-4 : ℝ) / 27) * y^1 + ((-4 : ℝ) / 27) * x^1 + ((2 : ℝ) / 27) * x^1 * y^1) * hf + (((-11 : ℝ) / 27) + ((4 : ℝ) / 27) * y^1 + ((4 : ℝ) / 27) * x^1 + ((-2 : ℝ) / 27) * x^1 * y^1) * hg - (((5 : ℝ) / 27) + ((-4 : ℝ) / 9) * y^1 + ((4 : ℝ) / 27) * y^2 + ((4 : ℝ) / 27) * x^1 + ((-2 : ℝ) / 27) * x^1 * y^1) * hm

theorem certificate_000011_0221 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y y = 0) (hg : fourCodeG 1 1 1 1 x x 1 y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((2 : ℝ) / 9) + ((-4 : ℝ) / 9) * y^1 + ((-7 : ℝ) / 9) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-14 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((7 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((-7 : ℝ) / 9) + ((-4 : ℝ) / 3) * y^1 + ((4 : ℝ) / 9) * y^2 + ((7 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hm

theorem certificate_000011_0222 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y y = 0) (hg : fourCodeG 1 1 1 1 x x 1 y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((11 : ℝ) / 9) + ((-7 : ℝ) / 9) * y^1 + ((-4 : ℝ) / 9) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-14 : ℝ) / 9) + ((7 : ℝ) / 9) * y^1 + ((4 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((2 : ℝ) / 9) + ((-1 : ℝ) / 1) * y^1 + ((4 : ℝ) / 9) * y^2 + ((4 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hm

theorem certificate_000011_1000 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x x 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-29 : ℝ) / 23) + ((8 : ℝ) / 23) * x^1) * hg - (((-52 : ℝ) / 23) + ((32 : ℝ) / 23) * x^1) * hm

theorem certificate_000011_1001 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x x 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 5) + ((-1 : ℝ) / 5) * x^1) * hg - (((11 : ℝ) / 5) + ((-4 : ℝ) / 5) * x^1) * hm

theorem certificate_000011_1002 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x x 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * x^1) * hf - (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^1) * hm

theorem certificate_000011_1010 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 x = 0) (hg : fourCodeG 1 1 1 1 x x x 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 9) + ((2 : ℝ) / 9) * x^1) * hg - (((-1 : ℝ) / 1) + ((2 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_1011 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 x = 0) (hg : fourCodeG 1 1 1 1 x x x 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((3 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hm

theorem certificate_000011_1012 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 x = 0) (hg : fourCodeG 1 1 1 1 x x x 1 x y = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 3)) * hg - (((-1 : ℝ) / 1)) * hm

theorem certificate_000011_1020 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 y = 0) (hg : fourCodeG 1 1 1 1 x x x 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 9) + ((-5 : ℝ) / 6) * y^1 + ((1 : ℝ) / 9) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-1 : ℝ) / 1) + ((5 : ℝ) / 6) * y^1 + ((5 : ℝ) / 18) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((-13 : ℝ) / 9) + ((1 : ℝ) / 18) * y^1 + ((2 : ℝ) / 9) * y^2 + ((11 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_000011_1021 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 y = 0) (hg : fourCodeG 1 1 1 1 x x x 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 9) + ((11 : ℝ) / 18) * y^1 + ((1 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((3 : ℝ) / 2) + ((-11 : ℝ) / 18) * y^1 + ((-7 : ℝ) / 18) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((55 : ℝ) / 18) + ((-1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 6) * y^2 + ((-13 : ℝ) / 9) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hm

theorem certificate_000011_1022 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 y = 0) (hg : fourCodeG 1 1 1 1 x x x 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-29 : ℝ) / 9) + ((11 : ℝ) / 9) * y^1 + ((8 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hf + (((5 : ℝ) / 3) + ((-11 : ℝ) / 9) * y^1 + ((-4 : ℝ) / 9) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hg - (((7 : ℝ) / 9) + ((-1 : ℝ) / 1) * y^1 + ((-1 : ℝ) / 3) * y^2 + ((-8 : ℝ) / 9) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hm

theorem certificate_000011_1100 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x 1 = 0) (hg : fourCodeG 1 1 1 1 x x x x 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 9) + ((2 : ℝ) / 9) * x^1) * hg - (((-1 : ℝ) / 1) + ((2 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_1101 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x 1 = 0) (hg : fourCodeG 1 1 1 1 x x x x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((3 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hm

theorem certificate_000011_1102 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x 1 = 0) (hg : fourCodeG 1 1 1 1 x x x x 1 y = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 3)) * hg - (((-1 : ℝ) / 1)) * hm

theorem certificate_000011_1110 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x x = 0) (hg : fourCodeG 1 1 1 1 x x x x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hg - (((-1 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hm

theorem certificate_000011_1111 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x x = 0) (hg : fourCodeG 1 1 1 1 x x x x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-5 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

theorem certificate_000011_1112 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x x = 0) (hg : fourCodeG 1 1 1 1 x x x x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((11 : ℝ) / 2) + ((-3 : ℝ) / 2) * x^1) * hf - (((9 : ℝ) / 2)) * hm

theorem certificate_000011_1120 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x y = 0) (hg : fourCodeG 1 1 1 1 x x x x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((11 : ℝ) / 9) + ((11 : ℝ) / 18) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-1 : ℝ) / 6) + ((-11 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((5 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 6) * y^2 + ((-1 : ℝ) / 6) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_000011_1121 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x y = 0) (hg : fourCodeG 1 1 1 1 x x x x y x = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hf + (((2 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((1 : ℝ) / 3) * y^1 + ((-2 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_1122 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x y = 0) (hg : fourCodeG 1 1 1 1 x x x x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((32 : ℝ) / 9) + ((-11 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hf + (((-2 : ℝ) / 1) + ((11 : ℝ) / 9) * y^1 + ((5 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hg - (((5 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((1 : ℝ) / 3) * y^2 + ((2 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_000011_1200 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y 1 = 0) (hg : fourCodeG 1 1 1 1 x x x y 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 9) + ((-5 : ℝ) / 6) * y^1 + ((1 : ℝ) / 9) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-1 : ℝ) / 1) + ((5 : ℝ) / 6) * y^1 + ((5 : ℝ) / 18) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((-13 : ℝ) / 9) + ((1 : ℝ) / 18) * y^1 + ((2 : ℝ) / 9) * y^2 + ((11 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_000011_1201 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y 1 = 0) (hg : fourCodeG 1 1 1 1 x x x y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 9) + ((11 : ℝ) / 18) * y^1 + ((1 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((3 : ℝ) / 2) + ((-11 : ℝ) / 18) * y^1 + ((-7 : ℝ) / 18) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((55 : ℝ) / 18) + ((-1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 6) * y^2 + ((-13 : ℝ) / 9) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hm

theorem certificate_000011_1202 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y 1 = 0) (hg : fourCodeG 1 1 1 1 x x x y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-29 : ℝ) / 9) + ((11 : ℝ) / 9) * y^1 + ((8 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hf + (((5 : ℝ) / 3) + ((-11 : ℝ) / 9) * y^1 + ((-4 : ℝ) / 9) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hg - (((7 : ℝ) / 9) + ((-1 : ℝ) / 1) * y^1 + ((-1 : ℝ) / 3) * y^2 + ((-8 : ℝ) / 9) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hm

theorem certificate_000011_1210 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y x = 0) (hg : fourCodeG 1 1 1 1 x x x y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((11 : ℝ) / 9) + ((11 : ℝ) / 18) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-1 : ℝ) / 6) + ((-11 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((5 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 6) * y^2 + ((-1 : ℝ) / 6) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_000011_1211 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y x = 0) (hg : fourCodeG 1 1 1 1 x x x y x x = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hf + (((2 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((1 : ℝ) / 3) * y^1 + ((-2 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_1212 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y x = 0) (hg : fourCodeG 1 1 1 1 x x x y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((32 : ℝ) / 9) + ((-11 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hf + (((-2 : ℝ) / 1) + ((11 : ℝ) / 9) * y^1 + ((5 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hg - (((5 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((1 : ℝ) / 3) * y^2 + ((2 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_000011_1220 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y y = 0) (hg : fourCodeG 1 1 1 1 x x x y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((-4 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-2 : ℝ) / 3) + ((4 : ℝ) / 9) * y^1 + ((1 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((-1 : ℝ) / 3) + ((-4 : ℝ) / 3) * y^1 + ((4 : ℝ) / 9) * y^2 + ((1 : ℝ) / 1) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_000011_1221 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y y = 0) (hg : fourCodeG 1 1 1 1 x x x y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-23 : ℝ) / 3) + ((-52 : ℝ) / 9) * y^1 + ((2 : ℝ) / 1) * x^1 + ((14 : ℝ) / 9) * x^1 * y^1) * hf + (((-37 : ℝ) / 3) + ((52 : ℝ) / 9) * y^1 + ((10 : ℝ) / 3) * x^1 + ((-14 : ℝ) / 9) * x^1 * y^1) * hg - (((-21 : ℝ) / 1) + ((-28 : ℝ) / 3) * y^1 + ((28 : ℝ) / 9) * y^2 + ((46 : ℝ) / 3) * x^1 + ((-14 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_000011_1222 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y y = 0) (hg : fourCodeG 1 1 1 1 x x x y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((-26 : ℝ) / 9) * y^1 + ((-2 : ℝ) / 3) * x^1 + ((7 : ℝ) / 9) * x^1 * y^1) * hf + (((-11 : ℝ) / 3) + ((26 : ℝ) / 9) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-7 : ℝ) / 9) * x^1 * y^1) * hg - (((-7 : ℝ) / 3) + ((-1 : ℝ) / 1) * y^1 + ((14 : ℝ) / 9) * y^2 + ((10 : ℝ) / 3) * x^1 + ((-7 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_000011_2000 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x y 1 1 1 = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hf + (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-7 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((2 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_2001 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x y 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 3) + ((-5 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * x^1 * y^1) * hf + (((1 : ℝ) / 2) + ((5 : ℝ) / 18) * y^1 + ((-1 : ℝ) / 6) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hg - (((1 : ℝ) / 1) + ((1 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 6) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hm

theorem certificate_000011_2002 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x y 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-31 : ℝ) / 33) + ((16 : ℝ) / 99) * y^1 + ((8 : ℝ) / 33) * x^1 + ((-2 : ℝ) / 99) * x^1 * y^1) * hf + (((1 : ℝ) / 3) + ((-16 : ℝ) / 99) * y^1 + ((2 : ℝ) / 99) * x^1 * y^1) * hg - (((1 : ℝ) / 3) + ((-16 : ℝ) / 99) * y^1 + ((4 : ℝ) / 99) * y^2 + ((2 : ℝ) / 99) * x^1 * y^1) * hm

theorem certificate_000011_2010 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 x = 0) (hg : fourCodeG 1 1 1 1 x x y 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((8 : ℝ) / 9) + ((-1 : ℝ) / 6) * y^1 + ((-2 : ℝ) / 9) * x^1 + ((1 : ℝ) / 18) * x^1 * y^1) * hf + (((-5 : ℝ) / 6) + ((1 : ℝ) / 6) * y^1 + ((5 : ℝ) / 18) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hg - (((-1 : ℝ) / 9) + ((5 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((1 : ℝ) / 18) * x^1) * hm

theorem certificate_000011_2011 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 x = 0) (hg : fourCodeG 1 1 1 1 x x y 1 x x = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hf + (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-8 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1) * hm

theorem certificate_000011_2012 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 x = 0) (hg : fourCodeG 1 1 1 1 x x y 1 x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-14 : ℝ) / 3) + ((8 : ℝ) / 9) * y^1 + ((11 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hf + (((14 : ℝ) / 9) + ((-8 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-16 : ℝ) / 9) * y^1 + ((4 : ℝ) / 9) * y^2 + ((8 : ℝ) / 9) * x^1) * hm

theorem certificate_000011_2020 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 y = 0) (hg : fourCodeG 1 1 1 1 x x y 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 9) + ((-1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hf + (((-8 : ℝ) / 9) + ((1 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hg - (((-5 : ℝ) / 9) + ((5 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hm

theorem certificate_000011_2021 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 y = 0) (hg : fourCodeG 1 1 1 1 x x y 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1) + ((1 : ℝ) / 3) * y^1 + ((2 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hf + (((13 : ℝ) / 9) + ((-1 : ℝ) / 3) * y^1 + ((-4 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hg - (((7 : ℝ) / 3) + ((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 9) * y^2 + ((-4 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hm

theorem certificate_000011_2022 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 y = 0) (hg : fourCodeG 1 1 1 1 x x y 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-20 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((5 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hf + (((13 : ℝ) / 9) + ((-4 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hg - (((10 : ℝ) / 9) + ((-2 : ℝ) / 3) * y^1 + ((1 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hm

theorem certificate_000011_2100 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x 1 = 0) (hg : fourCodeG 1 1 1 1 x x y x 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((8 : ℝ) / 9) + ((-1 : ℝ) / 6) * y^1 + ((-2 : ℝ) / 9) * x^1 + ((1 : ℝ) / 18) * x^1 * y^1) * hf + (((-5 : ℝ) / 6) + ((1 : ℝ) / 6) * y^1 + ((5 : ℝ) / 18) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hg - (((-1 : ℝ) / 9) + ((5 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((1 : ℝ) / 18) * x^1) * hm

theorem certificate_000011_2101 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x 1 = 0) (hg : fourCodeG 1 1 1 1 x x y x 1 x = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hf + (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-8 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1) * hm

theorem certificate_000011_2102 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x 1 = 0) (hg : fourCodeG 1 1 1 1 x x y x 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-14 : ℝ) / 3) + ((8 : ℝ) / 9) * y^1 + ((11 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hf + (((14 : ℝ) / 9) + ((-8 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-16 : ℝ) / 9) * y^1 + ((4 : ℝ) / 9) * y^2 + ((8 : ℝ) / 9) * x^1) * hm

theorem certificate_000011_2110 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x x = 0) (hg : fourCodeG 1 1 1 1 x x y x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 9) + ((-1 : ℝ) / 18) * y^1 + ((-1 : ℝ) / 9) * x^1) * hf + (((-7 : ℝ) / 18) + ((1 : ℝ) / 18) * y^1) * hg - (((2 : ℝ) / 9) + ((1 : ℝ) / 6) * y^1 + ((-1 : ℝ) / 9) * x^1) * hm

theorem certificate_000011_2111 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x x = 0) (hg : fourCodeG 1 1 1 1 x x y x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((26 : ℝ) / 9) + ((-19 : ℝ) / 18) * y^1 + ((-7 : ℝ) / 9) * x^1 + ((5 : ℝ) / 18) * x^1 * y^1) * hf + (((-43 : ℝ) / 18) + ((19 : ℝ) / 18) * y^1 + ((11 : ℝ) / 18) * x^1 + ((-5 : ℝ) / 18) * x^1 * y^1) * hg - (((-1 : ℝ) / 2) + ((17 : ℝ) / 9) * y^1 + ((-5 : ℝ) / 9) * y^2 + ((-7 : ℝ) / 9) * x^1 + ((5 : ℝ) / 18) * x^1 * y^1) * hm

theorem certificate_000011_2112 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x x = 0) (hg : fourCodeG 1 1 1 1 x x y x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((13 : ℝ) / 3) + ((-8 : ℝ) / 9) * y^1 + ((-10 : ℝ) / 9) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-11 : ℝ) / 9) + ((8 : ℝ) / 9) * y^1 + ((2 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((19 : ℝ) / 9) + ((16 : ℝ) / 9) * y^1 + ((-4 : ℝ) / 9) * y^2 + ((-10 : ℝ) / 9) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hm

theorem certificate_000011_2120 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x y = 0) (hg : fourCodeG 1 1 1 1 x x y x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((19 : ℝ) / 9) * y^1 + ((-2 : ℝ) / 3) * x^1 + ((-5 : ℝ) / 9) * x^1 * y^1) * hf + (((1 : ℝ) / 3) + ((-19 : ℝ) / 9) * y^1 + ((5 : ℝ) / 9) * x^1 * y^1) * hg - (((2 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((5 : ℝ) / 9) * y^2 + ((-2 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_2121 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x y = 0) (hg : fourCodeG 1 1 1 1 x x y x y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 3) + ((-19 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((5 : ℝ) / 9) * x^1 * y^1) * hf + (((-4 : ℝ) / 1) + ((19 : ℝ) / 9) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-5 : ℝ) / 9) * x^1 * y^1) * hg - (((-11 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((-5 : ℝ) / 9) * y^2 + ((2 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_2122 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x y = 0) (hg : fourCodeG 1 1 1 1 x x y x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((10 : ℝ) / 3) + ((-7 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-2 : ℝ) / 1) + ((7 : ℝ) / 9) * y^1 + ((2 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((1 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((-2 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_2200 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y 1 = 0) (hg : fourCodeG 1 1 1 1 x x y y 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 9) + ((-1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hf + (((-8 : ℝ) / 9) + ((1 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hg - (((-5 : ℝ) / 9) + ((5 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hm

theorem certificate_000011_2201 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y 1 = 0) (hg : fourCodeG 1 1 1 1 x x y y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1) + ((1 : ℝ) / 3) * y^1 + ((2 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hf + (((13 : ℝ) / 9) + ((-1 : ℝ) / 3) * y^1 + ((-4 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hg - (((7 : ℝ) / 3) + ((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 9) * y^2 + ((-4 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hm

theorem certificate_000011_2202 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y 1 = 0) (hg : fourCodeG 1 1 1 1 x x y y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-20 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((5 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hf + (((13 : ℝ) / 9) + ((-4 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hg - (((10 : ℝ) / 9) + ((-2 : ℝ) / 3) * y^1 + ((1 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hm

theorem certificate_000011_2210 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y x = 0) (hg : fourCodeG 1 1 1 1 x x y y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((19 : ℝ) / 9) * y^1 + ((-2 : ℝ) / 3) * x^1 + ((-5 : ℝ) / 9) * x^1 * y^1) * hf + (((1 : ℝ) / 3) + ((-19 : ℝ) / 9) * y^1 + ((5 : ℝ) / 9) * x^1 * y^1) * hg - (((2 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((5 : ℝ) / 9) * y^2 + ((-2 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_2211 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y x = 0) (hg : fourCodeG 1 1 1 1 x x y y x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 3) + ((-19 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((5 : ℝ) / 9) * x^1 * y^1) * hf + (((-4 : ℝ) / 1) + ((19 : ℝ) / 9) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-5 : ℝ) / 9) * x^1 * y^1) * hg - (((-11 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((-5 : ℝ) / 9) * y^2 + ((2 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_2212 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y x = 0) (hg : fourCodeG 1 1 1 1 x x y y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((10 : ℝ) / 3) + ((-7 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-2 : ℝ) / 1) + ((7 : ℝ) / 9) * y^1 + ((2 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((1 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((-2 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 3) * x^1) * hm

theorem certificate_000011_2220 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y y = 0) (hg : fourCodeG 1 1 1 1 x x y y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hg - (((-1 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hm

theorem certificate_000011_2221 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y y = 0) (hg : fourCodeG 1 1 1 1 x x y y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-5 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

theorem certificate_000011_2222 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y y = 0) (hg : fourCodeG 1 1 1 1 x x y y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hf + (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-1 : ℝ) / 1) + ((2 : ℝ) / 3) * x^1) * hm

/-- Complete code restrictions, obtained by the 81 polynomial certificates. -/
theorem code_table_000011 (x y d0 d1 d2 d3 : ℝ)
    (hm : x^2-4*x+1=0) (hx : 2<x) (hy : x<y)
    (h0 : d0=1 ∨ d0=x ∨ d0=y) (h1 : d1=1 ∨ d1=x ∨ d1=y)
    (h2 : d2=1 ∨ d2=x ∨ d2=y) (h3 : d3=1 ∨ d3=x ∨ d3=y)
    (hf : fourCodeF 1 1 1 d0 d1 d2=0) (hg : fourCodeG 1 1 1 1 x x d0 d1 d2 d3=0) :
    y=2*x ∧
    ((d0=x ∧ d1=1 ∧ d2=x ∧ d3=y) ∨
     (d0=x ∧ d1=x ∧ d2=1 ∧ d3=y) ∨
     (d0=x ∧ d1=x ∧ d2=y ∧ d3=x) ∨
     (d0=x ∧ d1=y ∧ d2=x ∧ d3=x)) := by
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    subst d0 <;> subst d1 <;> subst d2 <;> subst d3
  · have h := certificate_000011_0000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1012 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_000011_1020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1102 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_000011_1110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1121 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_000011_1122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1211 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_000011_1212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]

end Erdos132.Seven
#print axioms Erdos132.Seven.certificate_000011_0000
#print axioms Erdos132.Seven.certificate_000011_0001
#print axioms Erdos132.Seven.certificate_000011_0002
#print axioms Erdos132.Seven.certificate_000011_0010
#print axioms Erdos132.Seven.certificate_000011_0011
#print axioms Erdos132.Seven.certificate_000011_0012
#print axioms Erdos132.Seven.certificate_000011_0020
#print axioms Erdos132.Seven.certificate_000011_0021
#print axioms Erdos132.Seven.certificate_000011_0022
#print axioms Erdos132.Seven.certificate_000011_0100
#print axioms Erdos132.Seven.certificate_000011_0101
#print axioms Erdos132.Seven.certificate_000011_0102
#print axioms Erdos132.Seven.certificate_000011_0110
#print axioms Erdos132.Seven.certificate_000011_0111
#print axioms Erdos132.Seven.certificate_000011_0112
#print axioms Erdos132.Seven.certificate_000011_0120
#print axioms Erdos132.Seven.certificate_000011_0121
#print axioms Erdos132.Seven.certificate_000011_0122
#print axioms Erdos132.Seven.certificate_000011_0200
#print axioms Erdos132.Seven.certificate_000011_0201
#print axioms Erdos132.Seven.certificate_000011_0202
#print axioms Erdos132.Seven.certificate_000011_0210
#print axioms Erdos132.Seven.certificate_000011_0211
#print axioms Erdos132.Seven.certificate_000011_0212
#print axioms Erdos132.Seven.certificate_000011_0220
#print axioms Erdos132.Seven.certificate_000011_0221
#print axioms Erdos132.Seven.certificate_000011_0222
#print axioms Erdos132.Seven.certificate_000011_1000
#print axioms Erdos132.Seven.certificate_000011_1001
#print axioms Erdos132.Seven.certificate_000011_1002
#print axioms Erdos132.Seven.certificate_000011_1010
#print axioms Erdos132.Seven.certificate_000011_1011
#print axioms Erdos132.Seven.certificate_000011_1012
#print axioms Erdos132.Seven.certificate_000011_1020
#print axioms Erdos132.Seven.certificate_000011_1021
#print axioms Erdos132.Seven.certificate_000011_1022
#print axioms Erdos132.Seven.certificate_000011_1100
#print axioms Erdos132.Seven.certificate_000011_1101
#print axioms Erdos132.Seven.certificate_000011_1102
#print axioms Erdos132.Seven.certificate_000011_1110
#print axioms Erdos132.Seven.certificate_000011_1111
#print axioms Erdos132.Seven.certificate_000011_1112
#print axioms Erdos132.Seven.certificate_000011_1120
#print axioms Erdos132.Seven.certificate_000011_1121
#print axioms Erdos132.Seven.certificate_000011_1122
#print axioms Erdos132.Seven.certificate_000011_1200
#print axioms Erdos132.Seven.certificate_000011_1201
#print axioms Erdos132.Seven.certificate_000011_1202
#print axioms Erdos132.Seven.certificate_000011_1210
#print axioms Erdos132.Seven.certificate_000011_1211
#print axioms Erdos132.Seven.certificate_000011_1212
#print axioms Erdos132.Seven.certificate_000011_1220
#print axioms Erdos132.Seven.certificate_000011_1221
#print axioms Erdos132.Seven.certificate_000011_1222
#print axioms Erdos132.Seven.certificate_000011_2000
#print axioms Erdos132.Seven.certificate_000011_2001
#print axioms Erdos132.Seven.certificate_000011_2002
#print axioms Erdos132.Seven.certificate_000011_2010
#print axioms Erdos132.Seven.certificate_000011_2011
#print axioms Erdos132.Seven.certificate_000011_2012
#print axioms Erdos132.Seven.certificate_000011_2020
#print axioms Erdos132.Seven.certificate_000011_2021
#print axioms Erdos132.Seven.certificate_000011_2022
#print axioms Erdos132.Seven.certificate_000011_2100
#print axioms Erdos132.Seven.certificate_000011_2101
#print axioms Erdos132.Seven.certificate_000011_2102
#print axioms Erdos132.Seven.certificate_000011_2110
#print axioms Erdos132.Seven.certificate_000011_2111
#print axioms Erdos132.Seven.certificate_000011_2112
#print axioms Erdos132.Seven.certificate_000011_2120
#print axioms Erdos132.Seven.certificate_000011_2121
#print axioms Erdos132.Seven.certificate_000011_2122
#print axioms Erdos132.Seven.certificate_000011_2200
#print axioms Erdos132.Seven.certificate_000011_2201
#print axioms Erdos132.Seven.certificate_000011_2202
#print axioms Erdos132.Seven.certificate_000011_2210
#print axioms Erdos132.Seven.certificate_000011_2211
#print axioms Erdos132.Seven.certificate_000011_2212
#print axioms Erdos132.Seven.certificate_000011_2220
#print axioms Erdos132.Seven.certificate_000011_2221
#print axioms Erdos132.Seven.certificate_000011_2222
#print axioms Erdos132.Seven.code_table_000011
