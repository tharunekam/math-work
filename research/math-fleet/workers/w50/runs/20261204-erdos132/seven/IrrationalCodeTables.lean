import IrrationalAdjacent
import IrrationalComplement
import IrrationalGolden
import GoldenNonfree

namespace Erdos132.Seven

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

-- Exhaust all four-letter codes against the individual rational certificates.

theorem irrational_adjacent_code_table (x y a b c d : ℝ) (hx : 3 < x) (hy : x < y)
    (hm : x^2-4*x+1=0)
    (ha : a=1 ∨ a=x ∨ a=y) (hb : b=1 ∨ b=x ∨ b=y)
    (hc : c=1 ∨ c=x ∨ c=y) (hd : d=1 ∨ d=x ∨ d=y)
    (hf : fourCodeF 1 1 1 a b c = 0) (hg : fourCodeG 1 1 1 1 x x a b c d = 0) :
    y=2*x ∧
    ((a=x ∧ b=1 ∧ c=x ∧ d=y) ∨
     (a=x ∧ b=x ∧ c=1 ∧ d=y) ∨
     (a=x ∧ b=x ∧ c=y ∧ d=x) ∨
     (a=x ∧ b=y ∧ c=x ∧ d=x)) := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> rcases hd with hd | hd | hd <;>
    subst a <;> subst b <;> subst c <;> subst d
  · have h := certificate_000011_0000 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0001 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0002 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0010 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0011 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0012 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0020 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0022 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0100 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0101 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0102 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0110 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0111 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0121 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0122 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0200 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0202 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0211 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0212 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0220 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0221 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0222 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1000 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1001 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1002 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1010 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1011 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1012 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inl (⟨rfl,rfl,rfl,rfl⟩)⟩
  · have h := certificate_000011_1020 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1021 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1022 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1100 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1101 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1102 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl⟩))⟩
  · have h := certificate_000011_1110 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1111 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1112 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1120 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1121 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl⟩)))⟩
  · have h := certificate_000011_1122 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1200 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1201 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1202 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1210 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1211 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl⟩)))⟩
  · have h := certificate_000011_1212 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1220 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1221 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1222 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2001 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2002 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2010 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2012 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2020 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2021 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2022 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2100 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2102 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2110 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2111 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2112 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2120 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2121 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2122 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2200 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2201 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2202 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2210 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2211 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2212 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2220 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2221 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2222 x y hm hf hg
    norm_num at h

theorem irrational_complement_code_table (x y a b c d : ℝ) (hx : 3 < x) (hy : x < y)
    (hm : x^2-4*x+1=0)
    (ha : a=1 ∨ a=x ∨ a=y) (hb : b=1 ∨ b=x ∨ b=y)
    (hc : c=1 ∨ c=x ∨ c=y) (hd : d=1 ∨ d=x ∨ d=y)
    (hf : fourCodeF 1 1 x a b c = 0) (hg : fourCodeG 1 1 x x x x a b c d = 0) :
    y=2*x ∧
    ((a=1 ∧ b=1 ∧ c=x ∧ d=y) ∨
     (a=1 ∧ b=x ∧ c=1 ∧ d=y) ∨
     (a=x ∧ b=1 ∧ c=y ∧ d=x) ∨
     (a=x ∧ b=y ∧ c=1 ∧ d=x)) := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> rcases hd with hd | hd | hd <;>
    subst a <;> subst b <;> subst c <;> subst d
  · have h := certificate_001111_0000 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0001 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0002 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0010 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0011 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0012 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inl (⟨rfl,rfl,rfl,rfl⟩)⟩
  · have h := certificate_001111_0020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0021 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0022 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0100 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0101 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0102 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl⟩))⟩
  · have h := certificate_001111_0110 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0111 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0112 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0120 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0122 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0201 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0202 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0210 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0212 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0220 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0221 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0222 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1000 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1001 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1002 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1010 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1011 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1012 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1020 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1021 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl⟩)))⟩
  · have h := certificate_001111_1022 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1100 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1101 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1102 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1110 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1111 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1120 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1121 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1122 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1200 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1201 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl⟩)))⟩
  · have h := certificate_001111_1202 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1210 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1211 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1212 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1220 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1221 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1222 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2000 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2002 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2011 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2012 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2020 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2021 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2022 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2101 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2102 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2110 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2111 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2112 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2120 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2121 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2122 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2200 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2201 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2202 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2210 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2211 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2212 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2220 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2221 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2222 x y hm hf hg
    norm_num at h

theorem irrational_golden_code_table (x y a b c d : ℝ) (hx : 2 < x) (hy : x < y)
    (hm : x^2-3*x+1=0)
    (ha : a=1 ∨ a=x ∨ a=y) (hb : b=1 ∨ b=x ∨ b=y)
    (hc : c=1 ∨ c=x ∨ c=y) (hd : d=1 ∨ d=x ∨ d=y)
    (hf : fourCodeF 1 1 x a b c = 0) (hg : fourCodeG 1 1 x x 1 x a b c d = 0) :
    (a=x ∧ b=x ∧ c=1 ∧ d=1) ∨
     (a=1 ∧ b=1 ∧ c=y ∧ d=y ∧ y^2-(2+x)*y+x=0) ∨
     (a=x ∧ b=x ∧ c=y ∧ d=y ∧ y=3*x-1) ∨
     (a=y ∧ b=y ∧ c=x ∧ d=x ∧ y^2-(1+2*x)*y+x=0) := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> rcases hd with hd | hd | hd <;>
    subst a <;> subst b <;> subst c <;> subst d
  · have h := certificate_001101_0000 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0001 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0002 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0010 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0011 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0012 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0020 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0021 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0022 x y hm hf hg
    have hp : y^2-(2+x)*y+x=0 := by linear_combination h
    exact Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,hp⟩))
  · have h := certificate_001101_0100 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0101 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0102 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0110 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0111 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0112 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0120 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0122 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0200 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0201 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0202 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0211 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0212 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0220 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0221 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0222 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1000 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1001 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1002 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1010 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1011 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1020 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1021 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1022 x y hm hf hg
    norm_num at h
  · exact Or.inl (⟨rfl,rfl,rfl,rfl⟩)
  · have h := certificate_001101_1101 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1110 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1111 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1112 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1121 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1122 x y hm hf hg
    have hp : (y-1)*(y-(3*x-1))=0 := by linear_combination h
    have hy2 : y=3*x-1 := by
      have hh := (mul_eq_zero.mp hp).resolve_left (by linarith only [hx,hy])
      linarith only [hh]
    exact Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,hy2⟩)))
  · have h := certificate_001101_1200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1201 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1202 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1210 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1211 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1212 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1220 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1221 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1222 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2000 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2002 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2010 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2011 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2012 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2020 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2021 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2022 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2101 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2102 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2110 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2111 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2112 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2120 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2121 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2122 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2200 x y hm hf hg
    have hp : (y-x)*(y+x-3)=0 := by linear_combination h-hm
    rcases mul_eq_zero.mp hp with hp | hp <;> linarith only [hp,hx,hy]
  · have h := certificate_001101_2201 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2202 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2210 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2211 x y hm hf hg
    have hp : y^2-(1+2*x)*y+x=0 := by linear_combination h
    exact Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl,hp⟩)))
  · have h := certificate_001101_2212 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2220 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2221 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]

end Erdos132.Seven
#print axioms Erdos132.Seven.irrational_adjacent_code_table
#print axioms Erdos132.Seven.irrational_complement_code_table
#print axioms Erdos132.Seven.irrational_golden_code_table
