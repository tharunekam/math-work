import Mathlib.Data.Int.ModEq

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

namespace A154258.ModularGap.Classifier

def bounded (M x lo hi : ℤ) : Prop := lo*M ≤ 10000*x ∧ 10000*x ≤ hi*M

theorem possible_carries {M r v : ℤ} (hm : 0<M) (hr : 0≤r) (hrM : r<M)
    (hv : -M<v) (hvM : v<2*M) (hmod : r ≡ v [ZMOD M]) :
    r=v ∨ r=v+M ∨ r=v-M := by
  have hh : r%M=v%M := hmod
  rw [Int.emod_eq_of_lt hr hrM] at hh
  by_cases hpos : 0≤v
  · by_cases small : v<M
    · exact Or.inl (by rwa [Int.emod_eq_of_lt hpos small] at hh)
    · have hc : (v-M)%M=v%M := by simp
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hc
      exact Or.inr (Or.inr (hh.trans hc.symm))
  · have hc : (v+M)%M=v%M := by simp
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hc
    exact Or.inr (Or.inl (hh.trans hc.symm))

theorem odd_window {M A1 A2 A3 A4 B0 B1 B2 L U x y v r : ℤ} (hm : 0<M)
    (ha1 : bounded M A1 6179 6182) (ha2 : bounded M A2 3818 3821)
    (ha3 : bounded M A3 2358 2364) (ha4 : bounded M A4 1454 1463)
    (hb0 : bounded M B0 2760 2768) (hb1 : bounded M B1 1052 1060)
    (hb2 : bounded M B2 400 408)
    (hm12 : A1+A2=M) (hl4 : A4+B0=L) (hl2 : A2+B2=L)
    (hu2 : A2+B1=U) (hu3 : M-A3-B0=U)
    (ha : x=A1 ∨ x=A2 ∨ x=A3 ∨ x=A4 ∨ bounded M x 0 910)
    (hb : y=B0 ∨ y=B1 ∨ y=B2 ∨ bounded M y 0 157)
    (hs : v=x+y ∨ v=x-y ∨ v= -x+y ∨ v= -x-y)
    (hwindow : bounded M r 4200 4900) (hmod : r ≡ v [ZMOD M]) : r=L ∨ r=U := by
  simp only [bounded] at *
  have hx : 0≤10000*x ∧ 10000*x≤6182*M := by rcases ha with h|h|h|h|h <;> omega
  have hy : 0≤10000*y ∧ 10000*y≤2768*M := by rcases hb with h|h|h|h <;> omega
  have hv : -M<v ∧ v<2*M := by rcases hs with h|h|h|h <;> omega
  have hc := possible_carries hm (by omega : 0≤r) (by omega : r<M) hv.1 hv.2 hmod
  rcases ha with h|h|h|h|h <;> rcases hb with h'|h'|h'|h' <;>
    rcases hs with h''|h''|h''|h'' <;> rcases hc with h'''|h'''|h''' <;> omega

theorem even_window {M A1 A2 A3 A4 B0 B1 B2 L U x y r : ℤ} (hm : 0<M)
    (ha1 : bounded M A1 6179 6182) (ha2 : bounded M A2 3818 3821)
    (ha3 : bounded M A3 2358 2364) (ha4 : bounded M A4 1454 1463)
    (hb0 : bounded M B0 4468 4476) (hb1 : bounded M B1 1704 1712)
    (hb2 : bounded M B2 648 657)
    (hm12 : A1+A2=M) (hl1 : A1+B2=L) (hl3 : A3+B0=L) (hu1 : A1+B1=U)
    (ha : x=A1 ∨ x=A2 ∨ x=A3 ∨ x=A4 ∨ x= -A2 ∨ x= -A4 ∨ bounded M x (-910) 910)
    (hb : y=B0 ∨ y=B1 ∨ y=B2 ∨ bounded M y 0 253)
    (hwindow : bounded M r 6800 7920) (hmod : r ≡ x+y [ZMOD M]) : r=L ∨ r=U := by
  simp only [bounded] at *
  have hx : -3821*M≤10000*x ∧ 10000*x≤6182*M := by
    rcases ha with h|h|h|h|h|h|h <;> omega
  have hy : 0≤10000*y ∧ 10000*y≤4476*M := by rcases hb with h|h|h|h <;> omega
  have hc := possible_carries hm (by omega : 0≤r) (by omega : r<M)
    (by omega : -M<x+y) (by omega : x+y<2*M) hmod
  rcases ha with h|h|h|h|h|h|h <;> rcases hb with h'|h'|h'|h' <;>
    rcases hc with h''|h''|h'' <;> omega

#print axioms possible_carries
#print axioms odd_window
#print axioms even_window

end A154258.ModularGap.Classifier
