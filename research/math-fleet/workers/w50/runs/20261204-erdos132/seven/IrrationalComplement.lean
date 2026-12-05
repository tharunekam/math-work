import IrrationalCertificateCore

namespace Erdos132.Seven
open Erdos132.PlanarGram

-- Generated from code-certificates.jsonl. Each identity is checked by
-- linear_combination over the real polynomial ring, with exact rationals.
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem certificate_001111_0000 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 1 = 0) (hg : fourCodeG 1 1 x x x x 1 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-1 : ℝ) / 1)) * hm

theorem certificate_001111_0001 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 1 = 0) (hg : fourCodeG 1 1 x x x x 1 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^2) * hm

theorem certificate_001111_0002 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 1 = 0) (hg : fourCodeG 1 1 x x x x 1 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * x^1) * hf - (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^1) * hm

theorem certificate_001111_0010 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 x = 0) (hg : fourCodeG 1 1 x x x x 1 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-10 : ℝ) / 3) + ((4 : ℝ) / 3) * x^1) * hm

theorem certificate_001111_0011 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 x = 0) (hg : fourCodeG 1 1 x x x x 1 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((3 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^2) * hm

theorem certificate_001111_0012 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 x = 0) (hg : fourCodeG 1 1 x x x x 1 1 x y = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-1 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1) * hm

theorem certificate_001111_0020 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 y = 0) (hg : fourCodeG 1 1 x x x x 1 1 y 1 = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf + (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((2 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1) * hm

theorem certificate_001111_0021 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 y = 0) (hg : fourCodeG 1 1 x x x x 1 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((3 : ℝ) / 2) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1) * hf + (((9 : ℝ) / 2) + ((-3 : ℝ) / 2) * y^1 + ((-3 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hg - (((-1 : ℝ) / 2) + ((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 2) * y^2 + ((11 : ℝ) / 2) * x^1 + ((-2 : ℝ) / 1) * x^1 * y^1 + ((-3 : ℝ) / 2) * x^2 + ((1 : ℝ) / 2) * x^2 * y^1) * hm

theorem certificate_001111_0022 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 y = 0) (hg : fourCodeG 1 1 x x x x 1 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 1) + ((3 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hf + (((5 : ℝ) / 1) + ((-3 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hg - (((-3 : ℝ) / 1) + ((4 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * y^2 + ((2 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1 + ((1 : ℝ) / 1) * x^1 * y^2) * hm

theorem certificate_001111_0100 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x 1 = 0) (hg : fourCodeG 1 1 x x x x 1 x 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-10 : ℝ) / 3) + ((4 : ℝ) / 3) * x^1) * hm

theorem certificate_001111_0101 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x 1 = 0) (hg : fourCodeG 1 1 x x x x 1 x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((3 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^2) * hm

theorem certificate_001111_0102 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x 1 = 0) (hg : fourCodeG 1 1 x x x x 1 x 1 y = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-1 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1) * hm

theorem certificate_001111_0110 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x x = 0) (hg : fourCodeG 1 1 x x x x 1 x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-29 : ℝ) / 23) + ((8 : ℝ) / 23) * x^1) * hg - (((-1 : ℝ) / 1) + ((-5 : ℝ) / 23) * x^1 + ((8 : ℝ) / 23) * x^2) * hm

theorem certificate_001111_0111 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x x = 0) (hg : fourCodeG 1 1 x x x x 1 x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-26 : ℝ) / 3) + ((7 : ℝ) / 3) * x^1) * hg - (((-1 : ℝ) / 1) + ((-38 : ℝ) / 3) * x^1 + ((14 : ℝ) / 3) * x^2) * hm

theorem certificate_001111_0112 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x x = 0) (hg : fourCodeG 1 1 x x x x 1 x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-11 : ℝ) / 2) + ((3 : ℝ) / 2) * x^1) * hf - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 1) * x^1 + ((3 : ℝ) / 2) * x^2) * hm

theorem certificate_001111_0120 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x y = 0) (hg : fourCodeG 1 1 x x x x 1 x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((5 : ℝ) / 3) + ((5 : ℝ) / 6) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-3 : ℝ) / 2) + ((-5 : ℝ) / 6) * y^1 + ((1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 6) * y^2 + ((1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_001111_0121 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x y = 0) (hg : fourCodeG 1 1 x x x x 1 x y x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf + (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) * y^1 + ((4 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^2) * hm

theorem certificate_001111_0122 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x y = 0) (hg : fourCodeG 1 1 x x x x 1 x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-26 : ℝ) / 3) + ((19 : ℝ) / 3) * y^1 + ((7 : ℝ) / 3) * x^1 + ((-5 : ℝ) / 3) * x^1 * y^1) * hf + (((4 : ℝ) / 1) + ((-19 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((5 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-14 : ℝ) / 3) * y^2 + ((1 : ℝ) / 3) * x^1 * y^1 + ((5 : ℝ) / 3) * x^1 * y^2) * hm

theorem certificate_001111_0200 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y 1 = 0) (hg : fourCodeG 1 1 x x x x 1 y 1 1 = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf + (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((2 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1) * hm

theorem certificate_001111_0201 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y 1 = 0) (hg : fourCodeG 1 1 x x x x 1 y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((3 : ℝ) / 2) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1) * hf + (((9 : ℝ) / 2) + ((-3 : ℝ) / 2) * y^1 + ((-3 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hg - (((-1 : ℝ) / 2) + ((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 2) * y^2 + ((11 : ℝ) / 2) * x^1 + ((-2 : ℝ) / 1) * x^1 * y^1 + ((-3 : ℝ) / 2) * x^2 + ((1 : ℝ) / 2) * x^2 * y^1) * hm

theorem certificate_001111_0202 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y 1 = 0) (hg : fourCodeG 1 1 x x x x 1 y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 1) + ((3 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hf + (((5 : ℝ) / 1) + ((-3 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hg - (((-3 : ℝ) / 1) + ((4 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * y^2 + ((2 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1 + ((1 : ℝ) / 1) * x^1 * y^2) * hm

theorem certificate_001111_0210 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y x = 0) (hg : fourCodeG 1 1 x x x x 1 y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((5 : ℝ) / 3) + ((5 : ℝ) / 6) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-3 : ℝ) / 2) + ((-5 : ℝ) / 6) * y^1 + ((1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 6) * y^2 + ((1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_001111_0211 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y x = 0) (hg : fourCodeG 1 1 x x x x 1 y x x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf + (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) * y^1 + ((4 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^2) * hm

theorem certificate_001111_0212 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y x = 0) (hg : fourCodeG 1 1 x x x x 1 y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-26 : ℝ) / 3) + ((19 : ℝ) / 3) * y^1 + ((7 : ℝ) / 3) * x^1 + ((-5 : ℝ) / 3) * x^1 * y^1) * hf + (((4 : ℝ) / 1) + ((-19 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((5 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-14 : ℝ) / 3) * y^2 + ((1 : ℝ) / 3) * x^1 * y^1 + ((5 : ℝ) / 3) * x^1 * y^2) * hm

theorem certificate_001111_0220 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y y = 0) (hg : fourCodeG 1 1 x x x x 1 y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1) * x^1 + ((-2 : ℝ) / 1) * x^1 * y^1) * hf + (((-5 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 1) * x^1) * hm

theorem certificate_001111_0221 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y y = 0) (hg : fourCodeG 1 1 x x x x 1 y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((15 : ℝ) / 1) + ((-8 : ℝ) / 1) * y^1 + ((-4 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^1 * y^1) * hf + (((-31 : ℝ) / 1) + ((8 : ℝ) / 1) * y^1 + ((8 : ℝ) / 1) * x^1 + ((-2 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-35 : ℝ) / 1) * x^1 + ((10 : ℝ) / 1) * x^1 * y^1 + ((8 : ℝ) / 1) * x^2 + ((-2 : ℝ) / 1) * x^2 * y^1) * hm

theorem certificate_001111_0222 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y y = 0) (hg : fourCodeG 1 1 x x x x 1 y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-10 : ℝ) / 1) + ((2 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hf + (((7 : ℝ) / 1) + ((-2 : ℝ) / 1) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1 + ((-4 : ℝ) / 1) * x^1 * y^1 + ((1 : ℝ) / 1) * x^1 * y^2) * hm

theorem certificate_001111_1000 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 1 = 0) (hg : fourCodeG 1 1 x x x x x 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-29 : ℝ) / 23) + ((8 : ℝ) / 23) * x^1) * hg - (((-1 : ℝ) / 1) + ((-5 : ℝ) / 23) * x^1 + ((8 : ℝ) / 23) * x^2) * hm

theorem certificate_001111_1001 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 1 = 0) (hg : fourCodeG 1 1 x x x x x 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-26 : ℝ) / 3) + ((7 : ℝ) / 3) * x^1) * hg - (((-1 : ℝ) / 1) + ((-38 : ℝ) / 3) * x^1 + ((14 : ℝ) / 3) * x^2) * hm

theorem certificate_001111_1002 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 1 = 0) (hg : fourCodeG 1 1 x x x x x 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-13 : ℝ) / 3) + ((7 : ℝ) / 6) * x^1) * hf - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 1) * x^1 + ((7 : ℝ) / 3) * x^2) * hm

theorem certificate_001111_1010 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 x = 0) (hg : fourCodeG 1 1 x x x x x 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-10 : ℝ) / 3) + ((4 : ℝ) / 3) * x^1) * hm

theorem certificate_001111_1011 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 x = 0) (hg : fourCodeG 1 1 x x x x x 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((3 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^2) * hm

theorem certificate_001111_1012 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 x = 0) (hg : fourCodeG 1 1 x x x x x 1 x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((19 : ℝ) / 6) + ((-5 : ℝ) / 6) * x^1) * hf - (((13 : ℝ) / 6) + ((3 : ℝ) / 2) * x^1 + ((-5 : ℝ) / 6) * x^2) * hm

theorem certificate_001111_1020 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 y = 0) (hg : fourCodeG 1 1 x x x x x 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 3) + ((5 : ℝ) / 6) * y^1 + ((-2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-7 : ℝ) / 6) + ((-5 : ℝ) / 6) * y^1 + ((5 : ℝ) / 6) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((-5 : ℝ) / 6) + ((-1 : ℝ) / 3) * y^1 + ((1 : ℝ) / 6) * y^2 + ((3 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^2 + ((-1 : ℝ) / 6) * x^2 * y^1) * hm

theorem certificate_001111_1021 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 y = 0) (hg : fourCodeG 1 1 x x x x x 1 y x = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf + (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1) * hm

theorem certificate_001111_1022 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 y = 0) (hg : fourCodeG 1 1 x x x x x 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((8 : ℝ) / 1) + ((-3 : ℝ) / 1) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hf + (((-6 : ℝ) / 1) + ((3 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hg - (((1 : ℝ) / 1) + ((-4 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * y^2 + ((4 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^1 * y^1 + ((-1 : ℝ) / 1) * x^1 * y^2 + ((-3 : ℝ) / 1) * x^2 + ((1 : ℝ) / 1) * x^2 * y^1) * hm

theorem certificate_001111_1100 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x 1 = 0) (hg : fourCodeG 1 1 x x x x x x 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-10 : ℝ) / 3) + ((4 : ℝ) / 3) * x^1) * hm

theorem certificate_001111_1101 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x 1 = 0) (hg : fourCodeG 1 1 x x x x x x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((3 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^2) * hm

theorem certificate_001111_1102 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x 1 = 0) (hg : fourCodeG 1 1 x x x x x x 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((19 : ℝ) / 6) + ((-5 : ℝ) / 6) * x^1) * hf - (((13 : ℝ) / 6) + ((3 : ℝ) / 2) * x^1 + ((-5 : ℝ) / 6) * x^2) * hm

theorem certificate_001111_1110 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x x = 0) (hg : fourCodeG 1 1 x x x x x x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-1 : ℝ) / 1)) * hm

theorem certificate_001111_1111 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x x = 0) (hg : fourCodeG 1 1 x x x x x x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^2) * hm

theorem certificate_001111_1112 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x x = 0) (hg : fourCodeG 1 1 x x x x x x x y = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-1 : ℝ) / 1) * y^1) * hm

theorem certificate_001111_1120 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x y = 0) (hg : fourCodeG 1 1 x x x x x x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1) + ((1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-5 : ℝ) / 6) + ((-1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 6) * y^2 + ((1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1 + ((-1 : ℝ) / 6) * x^2 * y^1) * hm

theorem certificate_001111_1121 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x y = 0) (hg : fourCodeG 1 1 x x x x x x y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((11 : ℝ) / 2) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 2) * x^1 * y^1) * hf + (((-5 : ℝ) / 2) + ((-11 : ℝ) / 2) * y^1 + ((1 : ℝ) / 2) * x^1 + ((3 : ℝ) / 2) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((3 : ℝ) / 2) * y^2 + ((-3 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^2) * hm

theorem certificate_001111_1122 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x y = 0) (hg : fourCodeG 1 1 x x x x x x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((31 : ℝ) / 3) + ((-19 : ℝ) / 3) * y^1 + ((-8 : ℝ) / 3) * x^1 + ((5 : ℝ) / 3) * x^1 * y^1) * hf + (((-17 : ℝ) / 3) + ((19 : ℝ) / 3) * y^1 + ((4 : ℝ) / 3) * x^1 + ((-5 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((14 : ℝ) / 3) * y^2 + ((19 : ℝ) / 3) * x^1 + ((-10 : ℝ) / 3) * x^1 * y^1 + ((-5 : ℝ) / 3) * x^1 * y^2 + ((-8 : ℝ) / 3) * x^2 + ((5 : ℝ) / 3) * x^2 * y^1) * hm

theorem certificate_001111_1200 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y 1 = 0) (hg : fourCodeG 1 1 x x x x x y 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 3) + ((5 : ℝ) / 6) * y^1 + ((-2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-7 : ℝ) / 6) + ((-5 : ℝ) / 6) * y^1 + ((5 : ℝ) / 6) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((-5 : ℝ) / 6) + ((-1 : ℝ) / 3) * y^1 + ((1 : ℝ) / 6) * y^2 + ((3 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^2 + ((-1 : ℝ) / 6) * x^2 * y^1) * hm

theorem certificate_001111_1201 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y 1 = 0) (hg : fourCodeG 1 1 x x x x x y 1 x = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf + (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1) * hm

theorem certificate_001111_1202 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y 1 = 0) (hg : fourCodeG 1 1 x x x x x y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((8 : ℝ) / 1) + ((-3 : ℝ) / 1) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hf + (((-6 : ℝ) / 1) + ((3 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hg - (((1 : ℝ) / 1) + ((-4 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * y^2 + ((4 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^1 * y^1 + ((-1 : ℝ) / 1) * x^1 * y^2 + ((-3 : ℝ) / 1) * x^2 + ((1 : ℝ) / 1) * x^2 * y^1) * hm

theorem certificate_001111_1210 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y x = 0) (hg : fourCodeG 1 1 x x x x x y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1) + ((1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-5 : ℝ) / 6) + ((-1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 6) * y^2 + ((1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1 + ((-1 : ℝ) / 6) * x^2 * y^1) * hm

theorem certificate_001111_1211 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y x = 0) (hg : fourCodeG 1 1 x x x x x y x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((11 : ℝ) / 2) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 2) * x^1 * y^1) * hf + (((-5 : ℝ) / 2) + ((-11 : ℝ) / 2) * y^1 + ((1 : ℝ) / 2) * x^1 + ((3 : ℝ) / 2) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((3 : ℝ) / 2) * y^2 + ((-3 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^2) * hm

theorem certificate_001111_1212 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y x = 0) (hg : fourCodeG 1 1 x x x x x y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((31 : ℝ) / 3) + ((-19 : ℝ) / 3) * y^1 + ((-8 : ℝ) / 3) * x^1 + ((5 : ℝ) / 3) * x^1 * y^1) * hf + (((-17 : ℝ) / 3) + ((19 : ℝ) / 3) * y^1 + ((4 : ℝ) / 3) * x^1 + ((-5 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((14 : ℝ) / 3) * y^2 + ((19 : ℝ) / 3) * x^1 + ((-10 : ℝ) / 3) * x^1 * y^1 + ((-5 : ℝ) / 3) * x^1 * y^2 + ((-8 : ℝ) / 3) * x^2 + ((5 : ℝ) / 3) * x^2 * y^1) * hm

theorem certificate_001111_1220 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y y = 0) (hg : fourCodeG 1 1 x x x x x y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-13 : ℝ) / 1) + ((-8 : ℝ) / 1) * y^1 + ((4 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^1 * y^1) * hf + (((-3 : ℝ) / 1) + ((8 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-5 : ℝ) / 1) * x^1 + ((-14 : ℝ) / 1) * x^1 * y^1 + ((8 : ℝ) / 1) * x^2 + ((2 : ℝ) / 1) * x^2 * y^1) * hm

theorem certificate_001111_1221 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y y = 0) (hg : fourCodeG 1 1 x x x x x y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((-8 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hf + (((-14 : ℝ) / 3) + ((8 : ℝ) / 3) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-14 : ℝ) / 3) * x^1 + ((-4 : ℝ) / 3) * x^1 * y^1 + ((8 : ℝ) / 3) * x^2) * hm

theorem certificate_001111_1222 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y y = 0) (hg : fourCodeG 1 1 x x x x x y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((78 : ℝ) / 11) + ((-17 : ℝ) / 11) * y^1 + ((-19 : ℝ) / 11) * x^1 + ((4 : ℝ) / 11) * x^1 * y^1) * hf + (((-48 : ℝ) / 11) + ((17 : ℝ) / 11) * y^1 + ((10 : ℝ) / 11) * x^1 + ((-4 : ℝ) / 11) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((34 : ℝ) / 11) * x^1 + ((19 : ℝ) / 11) * x^1 * y^1 + ((-4 : ℝ) / 11) * x^1 * y^2 + ((-28 : ℝ) / 11) * x^2 + ((4 : ℝ) / 11) * x^2 * y^1) * hm

theorem certificate_001111_2000 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 1 = 0) (hg : fourCodeG 1 1 x x x x y 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 2) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1) * hf + (((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * y^1 + ((1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^1 + ((3 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^1 * y^2) * hm

theorem certificate_001111_2001 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 1 = 0) (hg : fourCodeG 1 1 x x x x y 1 1 x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hf + (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hg - (((-1 : ℝ) / 1) * y^1 + ((7 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1 + ((-2 : ℝ) / 3) * x^2) * hm

theorem certificate_001111_2002 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 1 = 0) (hg : fourCodeG 1 1 x x x x y 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-20 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((7 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hf + (((4 : ℝ) / 1) + ((-4 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((4 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_001111_2010 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 x = 0) (hg : fourCodeG 1 1 x x x x y 1 x 1 = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hf + (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hg - (((2 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1 + ((-4 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_001111_2011 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 x = 0) (hg : fourCodeG 1 1 x x x x y 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 1) + ((5 : ℝ) / 2) * y^1 + ((-1 : ℝ) / 2) * x^1 * y^1) * hf + (((13 : ℝ) / 2) + ((-5 : ℝ) / 2) * y^1 + ((-3 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hg - (((7 : ℝ) / 2) + ((7 : ℝ) / 2) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^1 * y^2 + ((-3 : ℝ) / 2) * x^2 + ((1 : ℝ) / 2) * x^2 * y^1) * hm

theorem certificate_001111_2012 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 x = 0) (hg : fourCodeG 1 1 x x x x y 1 x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((19 : ℝ) / 3) + ((-4 : ℝ) / 3) * y^1 + ((-8 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hf + (((-11 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((4 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hg - (((5 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_001111_2020 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 y = 0) (hg : fourCodeG 1 1 x x x x y 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1) + ((-5 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hf + (((-7 : ℝ) / 3) + ((5 : ℝ) / 3) * y^1 + ((2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hg - (((-7 : ℝ) / 3) + ((8 : ℝ) / 3) * y^1 + ((-4 : ℝ) / 3) * y^2 + ((2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1 + ((1 : ℝ) / 3) * x^1 * y^2) * hm

theorem certificate_001111_2021 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 y = 0) (hg : fourCodeG 1 1 x x x x y 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-18 : ℝ) / 1) + ((11 : ℝ) / 1) * y^1 + ((5 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1) * hf + (((26 : ℝ) / 1) + ((-11 : ℝ) / 1) * y^1 + ((-7 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^1 * y^1) * hg - (((7 : ℝ) / 1) + ((-16 : ℝ) / 1) * y^1 + ((8 : ℝ) / 1) * y^2 + ((26 : ℝ) / 1) * x^1 + ((-6 : ℝ) / 1) * x^1 * y^1 + ((-3 : ℝ) / 1) * x^1 * y^2 + ((-7 : ℝ) / 1) * x^2 + ((3 : ℝ) / 1) * x^2 * y^1) * hm

theorem certificate_001111_2022 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 y = 0) (hg : fourCodeG 1 1 x x x x y 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((12 : ℝ) / 1) + ((-4 : ℝ) / 1) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hf + (((-11 : ℝ) / 1) + ((4 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hg - (((-2 : ℝ) / 1) * y^1 + ((1 : ℝ) / 1) * y^2) * hm

theorem certificate_001111_2100 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x 1 = 0) (hg : fourCodeG 1 1 x x x x y x 1 1 = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hf + (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hg - (((2 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1 + ((-4 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_001111_2101 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x 1 = 0) (hg : fourCodeG 1 1 x x x x y x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 1) + ((5 : ℝ) / 2) * y^1 + ((-1 : ℝ) / 2) * x^1 * y^1) * hf + (((13 : ℝ) / 2) + ((-5 : ℝ) / 2) * y^1 + ((-3 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hg - (((7 : ℝ) / 2) + ((7 : ℝ) / 2) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^1 * y^2 + ((-3 : ℝ) / 2) * x^2 + ((1 : ℝ) / 2) * x^2 * y^1) * hm

theorem certificate_001111_2102 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x 1 = 0) (hg : fourCodeG 1 1 x x x x y x 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((19 : ℝ) / 3) + ((-4 : ℝ) / 3) * y^1 + ((-8 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hf + (((-11 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((4 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hg - (((5 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

theorem certificate_001111_2110 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x x = 0) (hg : fourCodeG 1 1 x x x x y x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((5 : ℝ) / 1) + ((5 : ℝ) / 2) * y^1 + ((-2 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1) * hf + (((-1 : ℝ) / 2) + ((-5 : ℝ) / 2) * y^1 + ((1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1 + ((5 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^1 * y^2 + ((-3 : ℝ) / 2) * x^2) * hm

theorem certificate_001111_2111 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x x = 0) (hg : fourCodeG 1 1 x x x x y x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1) + ((-7 : ℝ) / 2) * y^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hf + (((-5 : ℝ) / 1) + ((7 : ℝ) / 2) * y^1 + ((3 : ℝ) / 2) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-5 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 2) * x^1 * y^1 + ((1 : ℝ) / 1) * x^1 * y^2 + ((3 : ℝ) / 1) * x^2 + ((-1 : ℝ) / 1) * x^2 * y^1) * hm

theorem certificate_001111_2112 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x x = 0) (hg : fourCodeG 1 1 x x x x y x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((90 : ℝ) / 11) + ((-20 : ℝ) / 11) * y^1 + ((-27 : ℝ) / 11) * x^1 + ((6 : ℝ) / 11) * x^1 * y^1) * hf + (((-50 : ℝ) / 11) + ((20 : ℝ) / 11) * y^1 + ((15 : ℝ) / 11) * x^1 + ((-6 : ℝ) / 11) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((46 : ℝ) / 11) * x^1 + ((-12 : ℝ) / 11) * x^2) * hm

theorem certificate_001111_2120 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x y = 0) (hg : fourCodeG 1 1 x x x x y x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((2 : ℝ) / 1) + ((5 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hf + (((-2 : ℝ) / 3) + ((-5 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((4 : ℝ) / 3) * y^2 + ((2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1 + ((-1 : ℝ) / 3) * x^1 * y^2) * hm

theorem certificate_001111_2121 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x y = 0) (hg : fourCodeG 1 1 x x x x y x y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1) + ((-11 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 * y^1) * hf + (((-7 : ℝ) / 1) + ((11 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-8 : ℝ) / 1) * y^2 + ((-5 : ℝ) / 1) * x^1 + ((8 : ℝ) / 1) * x^1 * y^1 + ((3 : ℝ) / 1) * x^1 * y^2 + ((2 : ℝ) / 1) * x^2 + ((-3 : ℝ) / 1) * x^2 * y^1) * hm

theorem certificate_001111_2122 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x y = 0) (hg : fourCodeG 1 1 x x x x y x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((16 : ℝ) / 3) + ((-7 : ℝ) / 3) * y^1 + ((-5 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hf + (((-14 : ℝ) / 3) + ((7 : ℝ) / 3) * y^1 + ((4 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((2 : ℝ) / 3) * y^2 + ((4 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hm

theorem certificate_001111_2200 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y 1 = 0) (hg : fourCodeG 1 1 x x x x y y 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1) + ((-5 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hf + (((-7 : ℝ) / 3) + ((5 : ℝ) / 3) * y^1 + ((2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hg - (((-7 : ℝ) / 3) + ((8 : ℝ) / 3) * y^1 + ((-4 : ℝ) / 3) * y^2 + ((2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1 + ((1 : ℝ) / 3) * x^1 * y^2) * hm

theorem certificate_001111_2201 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y 1 = 0) (hg : fourCodeG 1 1 x x x x y y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-18 : ℝ) / 1) + ((11 : ℝ) / 1) * y^1 + ((5 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1) * hf + (((26 : ℝ) / 1) + ((-11 : ℝ) / 1) * y^1 + ((-7 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^1 * y^1) * hg - (((7 : ℝ) / 1) + ((-16 : ℝ) / 1) * y^1 + ((8 : ℝ) / 1) * y^2 + ((26 : ℝ) / 1) * x^1 + ((-6 : ℝ) / 1) * x^1 * y^1 + ((-3 : ℝ) / 1) * x^1 * y^2 + ((-7 : ℝ) / 1) * x^2 + ((3 : ℝ) / 1) * x^2 * y^1) * hm

theorem certificate_001111_2202 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y 1 = 0) (hg : fourCodeG 1 1 x x x x y y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((12 : ℝ) / 1) + ((-4 : ℝ) / 1) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hf + (((-11 : ℝ) / 1) + ((4 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hg - (((-2 : ℝ) / 1) * y^1 + ((1 : ℝ) / 1) * y^2) * hm

theorem certificate_001111_2210 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y x = 0) (hg : fourCodeG 1 1 x x x x y y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((2 : ℝ) / 1) + ((5 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hf + (((-2 : ℝ) / 3) + ((-5 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((4 : ℝ) / 3) * y^2 + ((2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1 + ((-1 : ℝ) / 3) * x^1 * y^2) * hm

theorem certificate_001111_2211 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y x = 0) (hg : fourCodeG 1 1 x x x x y y x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1) + ((-11 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 * y^1) * hf + (((-7 : ℝ) / 1) + ((11 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-8 : ℝ) / 1) * y^2 + ((-5 : ℝ) / 1) * x^1 + ((8 : ℝ) / 1) * x^1 * y^1 + ((3 : ℝ) / 1) * x^1 * y^2 + ((2 : ℝ) / 1) * x^2 + ((-3 : ℝ) / 1) * x^2 * y^1) * hm

theorem certificate_001111_2212 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y x = 0) (hg : fourCodeG 1 1 x x x x y y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((16 : ℝ) / 3) + ((-7 : ℝ) / 3) * y^1 + ((-5 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hf + (((-14 : ℝ) / 3) + ((7 : ℝ) / 3) * y^1 + ((4 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((2 : ℝ) / 3) * y^2 + ((4 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hm

theorem certificate_001111_2220 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y y = 0) (hg : fourCodeG 1 1 x x x x y y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-1 : ℝ) / 1)) * hm

theorem certificate_001111_2221 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y y = 0) (hg : fourCodeG 1 1 x x x x y y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^2) * hm

theorem certificate_001111_2222 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y y = 0) (hg : fourCodeG 1 1 x x x x y y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hf + (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1)) * hm

/-- Complete code restrictions, obtained by the 81 polynomial certificates. -/
theorem code_table_001111 (x y d0 d1 d2 d3 : ℝ)
    (hm : x^2-4*x+1=0) (hx : 2<x) (hy : x<y)
    (h0 : d0=1 ∨ d0=x ∨ d0=y) (h1 : d1=1 ∨ d1=x ∨ d1=y)
    (h2 : d2=1 ∨ d2=x ∨ d2=y) (h3 : d3=1 ∨ d3=x ∨ d3=y)
    (hf : fourCodeF 1 1 x d0 d1 d2=0) (hg : fourCodeG 1 1 x x x x d0 d1 d2 d3=0) :
    y=2*x ∧
    ((d0=1 ∧ d1=1 ∧ d2=x ∧ d3=y) ∨
     (d0=1 ∧ d1=x ∧ d2=1 ∧ d3=y) ∨
     (d0=x ∧ d1=1 ∧ d2=y ∧ d3=x) ∨
     (d0=x ∧ d1=y ∧ d2=1 ∧ d3=x)) := by
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    subst d0 <;> subst d1 <;> subst d2 <;> subst d3
  · have h := certificate_001111_0000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0012 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_001111_0020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0102 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_001111_0110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1021 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_001111_1022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1201 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_001111_1202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]

end Erdos132.Seven
#print axioms Erdos132.Seven.certificate_001111_0000
#print axioms Erdos132.Seven.certificate_001111_0001
#print axioms Erdos132.Seven.certificate_001111_0002
#print axioms Erdos132.Seven.certificate_001111_0010
#print axioms Erdos132.Seven.certificate_001111_0011
#print axioms Erdos132.Seven.certificate_001111_0012
#print axioms Erdos132.Seven.certificate_001111_0020
#print axioms Erdos132.Seven.certificate_001111_0021
#print axioms Erdos132.Seven.certificate_001111_0022
#print axioms Erdos132.Seven.certificate_001111_0100
#print axioms Erdos132.Seven.certificate_001111_0101
#print axioms Erdos132.Seven.certificate_001111_0102
#print axioms Erdos132.Seven.certificate_001111_0110
#print axioms Erdos132.Seven.certificate_001111_0111
#print axioms Erdos132.Seven.certificate_001111_0112
#print axioms Erdos132.Seven.certificate_001111_0120
#print axioms Erdos132.Seven.certificate_001111_0121
#print axioms Erdos132.Seven.certificate_001111_0122
#print axioms Erdos132.Seven.certificate_001111_0200
#print axioms Erdos132.Seven.certificate_001111_0201
#print axioms Erdos132.Seven.certificate_001111_0202
#print axioms Erdos132.Seven.certificate_001111_0210
#print axioms Erdos132.Seven.certificate_001111_0211
#print axioms Erdos132.Seven.certificate_001111_0212
#print axioms Erdos132.Seven.certificate_001111_0220
#print axioms Erdos132.Seven.certificate_001111_0221
#print axioms Erdos132.Seven.certificate_001111_0222
#print axioms Erdos132.Seven.certificate_001111_1000
#print axioms Erdos132.Seven.certificate_001111_1001
#print axioms Erdos132.Seven.certificate_001111_1002
#print axioms Erdos132.Seven.certificate_001111_1010
#print axioms Erdos132.Seven.certificate_001111_1011
#print axioms Erdos132.Seven.certificate_001111_1012
#print axioms Erdos132.Seven.certificate_001111_1020
#print axioms Erdos132.Seven.certificate_001111_1021
#print axioms Erdos132.Seven.certificate_001111_1022
#print axioms Erdos132.Seven.certificate_001111_1100
#print axioms Erdos132.Seven.certificate_001111_1101
#print axioms Erdos132.Seven.certificate_001111_1102
#print axioms Erdos132.Seven.certificate_001111_1110
#print axioms Erdos132.Seven.certificate_001111_1111
#print axioms Erdos132.Seven.certificate_001111_1112
#print axioms Erdos132.Seven.certificate_001111_1120
#print axioms Erdos132.Seven.certificate_001111_1121
#print axioms Erdos132.Seven.certificate_001111_1122
#print axioms Erdos132.Seven.certificate_001111_1200
#print axioms Erdos132.Seven.certificate_001111_1201
#print axioms Erdos132.Seven.certificate_001111_1202
#print axioms Erdos132.Seven.certificate_001111_1210
#print axioms Erdos132.Seven.certificate_001111_1211
#print axioms Erdos132.Seven.certificate_001111_1212
#print axioms Erdos132.Seven.certificate_001111_1220
#print axioms Erdos132.Seven.certificate_001111_1221
#print axioms Erdos132.Seven.certificate_001111_1222
#print axioms Erdos132.Seven.certificate_001111_2000
#print axioms Erdos132.Seven.certificate_001111_2001
#print axioms Erdos132.Seven.certificate_001111_2002
#print axioms Erdos132.Seven.certificate_001111_2010
#print axioms Erdos132.Seven.certificate_001111_2011
#print axioms Erdos132.Seven.certificate_001111_2012
#print axioms Erdos132.Seven.certificate_001111_2020
#print axioms Erdos132.Seven.certificate_001111_2021
#print axioms Erdos132.Seven.certificate_001111_2022
#print axioms Erdos132.Seven.certificate_001111_2100
#print axioms Erdos132.Seven.certificate_001111_2101
#print axioms Erdos132.Seven.certificate_001111_2102
#print axioms Erdos132.Seven.certificate_001111_2110
#print axioms Erdos132.Seven.certificate_001111_2111
#print axioms Erdos132.Seven.certificate_001111_2112
#print axioms Erdos132.Seven.certificate_001111_2120
#print axioms Erdos132.Seven.certificate_001111_2121
#print axioms Erdos132.Seven.certificate_001111_2122
#print axioms Erdos132.Seven.certificate_001111_2200
#print axioms Erdos132.Seven.certificate_001111_2201
#print axioms Erdos132.Seven.certificate_001111_2202
#print axioms Erdos132.Seven.certificate_001111_2210
#print axioms Erdos132.Seven.certificate_001111_2211
#print axioms Erdos132.Seven.certificate_001111_2212
#print axioms Erdos132.Seven.certificate_001111_2220
#print axioms Erdos132.Seven.certificate_001111_2221
#print axioms Erdos132.Seven.certificate_001111_2222
#print axioms Erdos132.Seven.code_table_001111
