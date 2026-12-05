module

prelude
public import ChargedUpperShell
public import IntegerBinRounding

@[expose] public section
namespace Erdos41.RoundedGridLedger
open RankIntervals FiniteTestHistogram IntegerHistogram GeometricBinLedger
open CubicGeometricCertificate (binWidth entry testNorm)
open IntegerBinRounding (shrink)

theorem width_bounds (R v : Nat) (K : Nat → Nat) (j : Nat) (vp : 0<v)
    (order : K (j+1)≤K j) (room : R*v≤K j-K (j+1)) :
    ((R-1:Nat):Int)*binWidth K j≤((R*v:Nat):Int)*binWidth (shrink v K) j ∧
    ((R*v:Nat):Int)*binWidth (shrink v K) j≤((R+1:Nat):Int)*binWidth K j := by
  have h := IntegerBinRounding.width R v (K j) (K (j+1)) vp order room
  exact ⟨Int.ofNat_le.mpr h.1,Int.ofNat_le.mpr h.2⟩

theorem charge (J R v : Nat) (K C : Nat → Nat) (vp : 0<v)
    (down : ∀j<J,K (j+1)≤K j) (room : ∀j<J,R*v≤K j-K (j+1)) :
    ((R*v:Nat):Int)*ChargedGeometricCertificate.chargeMass J (shrink v K) C ≤
    ((R+1:Nat):Int)*ChargedGeometricCertificate.chargeMass J K C := by
  unfold ChargedGeometricCertificate.chargeMass
  rw [←FiniteWindowDuality.total_left,←FiniteWindowDuality.total_left]
  apply PrimitiveQuarticMass.total_mono
  intro j hj
  have inside := List.mem_range.mp hj
  have h := (width_bounds R v K j vp (down j inside) (room j inside)).2
  simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_right h (Int.ofNat_zero_le (C j))

theorem signal (J R v : Nat) (K G : Nat → Nat) (V : Nat → Nat → Nat)
    (selection : Nat → Nat → Option Nat) (vp : 0<v) (down : ∀j<J,K (j+1)≤K j)
    (room : ∀j<J,R*v≤K j-K (j+1)) :
    (((R-1)^2:Nat):Int)*ChargedGeometricCertificate.signal J K V G selection ≤
    (((R*v)^2:Nat):Int)*ChargedGeometricCertificate.signal J (shrink v K) V G selection := by
  unfold ChargedGeometricCertificate.signal
  rw [←FiniteWindowDuality.total_left,←FiniteWindowDuality.total_left]
  apply PrimitiveQuarticMass.total_mono
  intro p hp
  obtain ⟨j,k⟩ := p
  obtain ⟨hj,hk⟩ := (QuadrupleEnumeration.mem_pairs _ _ _).mp hp
  have jJ := List.mem_range.mp hj
  have kJ := List.mem_range.mp hk
  let d (i : Nat) := K i-K (i+1)
  let e (i : Nat) := shrink v K i-shrink v K (i+1)
  let w := V j k*entry G selection j k
  have h1 : (R-1)*d j≤(R*v)*e j :=
    (IntegerBinRounding.width R v (K j) (K (j+1)) vp (down j jJ) (room j jJ)).1
  have h2 : (R-1)*d k≤(R*v)*e k :=
    (IntegerBinRounding.width R v (K k) (K (k+1)) vp (down k kJ) (room k kJ)).1
  have nat : (R-1)^2*(d j*d k*w)≤(R*v)^2*(e j*e k*w) := by
    calc
      _ = ((R-1)*d j)*((R-1)*d k)*w := by grind
      _ ≤ ((R*v)*e j)*((R*v)*e k)*w := Nat.mul_le_mul_right w (Nat.mul_le_mul h1 h2)
      _ = _ := by grind
  simpa only [d,e,w,binWidth,cast_mul,cast_pow] using Int.ofNat_le.mpr nat

theorem norm (J R v : Nat) (T G : Nat → Nat) (vp : 0<v) (down : ∀j<J,T (j+1)≤T j)
    (room : ∀j<J,R*v≤T j-T (j+1)) :
    ((R*v:Nat):Int)*testNorm (shrink v T J) J (shrink v T) G≤
    ((R+1:Nat):Int)*testNorm (T J) J T G := by
  let V := shrink v T
  have widths (j : Nat) (hj : j≤J) :
      (R*v)*width (cell V G (V J) J j)≤(R+1)*width (cell T G (T J) J j) := by
    by_cases last : j=J
    · subst j
      have plateau (F : Nat → Nat) : width (cell F G (F J) J J)=2*F J := by
        unfold width cell
        simp only [if_true]
        omega
      rw [plateau,plateau]
      change (R*v)*(2*(T J/v))≤(R+1)*(2*T J)
      calc
        _ = (2*R)*(v*(T J/v)) := by grind
        _ ≤ (2*R)*T J := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
        _ ≤ (R+1)*(2*T J) := by grind
    · have partial (F : Nat → Nat) : width (cell F G (F J) J j)=F j-F (j+1) := by
        unfold width cell
        simp only [if_neg last]
        omega
      rw [partial,partial]
      exact (IntegerBinRounding.width R v (T j) (T (j+1)) vp
        (down j (by omega)) (room j (by omega))).2
  unfold testNorm cells
  rw [WindowEnergyExpansion.total_map,WindowEnergyExpansion.total_map,
    ←FiniteWindowDuality.total_left,←FiniteWindowDuality.total_left]
  apply PrimitiveQuarticMass.total_mono
  intro j hj
  have sz := widths j (by have := List.mem_range.mp hj; omega)
  have h := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr sz) (Int.sq_nonneg (G j:Int))
  simpa only [cast_mul,Int.mul_assoc,cell] using h

end Erdos41.RoundedGridLedger
#print axioms Erdos41.RoundedGridLedger.charge
#print axioms Erdos41.RoundedGridLedger.signal
#print axioms Erdos41.RoundedGridLedger.norm
