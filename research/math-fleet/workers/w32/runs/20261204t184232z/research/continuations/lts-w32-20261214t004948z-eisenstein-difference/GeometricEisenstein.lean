import Mathlib

namespace W32GeometricEisenstein

theorem entropy_gap_certificate : (7 : ℕ)^42 > 2^109 := by norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem entropy_tenth_certificate : (7 : ℕ)^420 > 2^1139 := by decide

theorem local_representation_mass : 7 + 6*4 + 6*2 + 6 = (49 : ℕ) := by decide

theorem local_norm_mean : (6*4 + 6*2*3 + 6*4 : ℚ)/49 = 12/7 := by norm_num

def hn (p : ℤ × ℤ) : ℤ := p.1*p.1-p.1*p.2+p.2*p.2

def ha (p q : ℤ × ℤ) : ℤ × ℤ := (p.1+q.1,p.2+q.2)

def hs (p q : ℤ × ℤ) : ℤ × ℤ := (p.1-q.1,p.2-q.2)

def hm (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1*q.1-p.2*q.2,p.1*q.2+p.2*q.1-p.2*q.2)

theorem norm_mul (p q : ℤ × ℤ) : hn (hm p q) = hn p * hn q := by
  unfold hn hm
  ring

def seedHex : Finset (ℤ × ℤ) :=
  {(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)}

def seedCloud : Finset (ℤ × ℤ) :=
  (seedHex ×ˢ seedHex).image fun p => ha (hm (3,-2) p.1) (hm (5,2) p.2)

def seedA : Finset (ℤ × ℤ) :=
  (seedCloud.filter fun p => p.1 % 2 = 0).erase (0,0)

def seedB : Finset (ℤ × ℤ) :=
  seedCloud.filter fun p => p.1 % 2 = 1

def seedPalette : Finset ℤ :=
  (seedA ×ˢ seedB).image fun p => hn (hs p.1 p.2)

set_option maxRecDepth 12000 in
theorem seedA_card : seedA.card = 24 := by decide

set_option maxRecDepth 12000 in
theorem seedB_card : seedB.card = 24 := by decide

set_option maxRecDepth 12000 in
theorem seed_disjoint : Disjoint seedA seedB := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem seed_palette_card : seedPalette.card = 25 := by decide

end W32GeometricEisenstein
