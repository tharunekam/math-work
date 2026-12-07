import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos132.CircleRadiusGrowth

/-- Exact count behind the finite m^(8/7) distinct-distance bound. The
incidence premise follows from the union of t chosen spoke palettes.
I bounds the number of common lengths in two such palettes. -/
theorem seventh_power (m D s I : ℕ) (many : 3≤m) (core : m≤3*D)
    (overlap : I^3*m^2 ≤ (220:ℕ)^3*D^4)
    (incidence : ∀ t : ℕ, t≤s → t*m≤2*D+t^2*I) :
    s*m≤4*D ∨ m^8≤(5390:ℕ)^3*D^7 := by
  let t := 4*D/m+1
  have mp : 0<m := by omega
  have dp : 0<D := by omega
  have floorLe := Nat.div_mul_le_self (4*D) m
  have rem := Nat.mod_lt (4*D) mp
  have parts := Nat.mod_add_div (4*D) m
  rw [Nat.mul_comm m (4*D/m)] at parts
  have product : t*m=(4*D/m)*m+m := by simp [t,Nat.add_mul]
  have lo : 4*D<t*m := by omega
  have hi : t*m≤7*D := by omega
  by_cases few : s<t
  · left
    change s<4*D/m+1 at few
    have h : s≤4*D/m := by omega
    exact (Nat.mul_le_mul_right m h).trans floorLe
  right
  have sample := incidence t (by omega)
  have mass : 2*D≤t^2*I := by omega
  have sq := Nat.pow_le_pow_left hi 2
  have transport := Nat.mul_le_mul_right I sq
  have rect : 2*m^2 ≤ 49*D*I := by
    apply Nat.le_of_mul_le_mul_left (c:=D) _ dp
    calc
      D*(2*m^2)=(2*D)*m^2 := by ring
      _≤(t^2*I)*m^2 := Nat.mul_le_mul_right _ mass
      _=(t*m)^2*I := by ring
      _≤(7*D)^2*I := transport
      _=D*(49*D*I) := by ring
  have cube := Nat.pow_le_pow_left rect 3
  have finish : 8*m^8 ≤ 8*((5390:ℕ)^3*D^7) := calc
    _=(2*m^2)^3*m^2 := by ring
    _≤(49*D*I)^3*m^2 := Nat.mul_le_mul_right _ cube
    _=(49*D)^3*(I^3*m^2) := by ring
    _≤(49*D)^3*((220:ℕ)^3*D^4) := Nat.mul_le_mul_left _ overlap
    _=8*((5390:ℕ)^3*D^7) := by ring
  exact Nat.le_of_mul_le_mul_left finish (by decide)

/-- A convenient integer form of D ≥ (m/40) min(s,m^(1/7)). -/
theorem uniform_forty (m D s I : ℕ) (many : 3≤m) (core : m≤3*D)
    (overlap : I^3*m^2 ≤ (220:ℕ)^3*D^4)
    (incidence : ∀ t : ℕ, t≤s → t*m≤2*D+t^2*I) :
    s*m≤4*D ∨ m^8≤(40*D)^7 := by
  rcases seventh_power m D s I many core overlap incidence with few|bound
  · exact Or.inl few
  right
  calc
    m^8 ≤ (5390:ℕ)^3*D^7 := bound
    _≤40^7*D^7 := Nat.mul_le_mul_right _ (by norm_num)
    _=(40*D)^7 := by ring

end Erdos132.CircleRadiusGrowth
#print axioms Erdos132.CircleRadiusGrowth.seventh_power
#print axioms Erdos132.CircleRadiusGrowth.uniform_forty
