module
prelude
public import PaletteZeroDensity

@[expose] public section
namespace Erdos41.PaletteCubicClearing
open HereditaryPaletteEnergy PalettePeriods PaletteProductTest PaletteGridNorm PalettePhysicalEnergy PaletteZeroDensity

/-- A single physical cubic bound valid for arbitrarily small subrows as well. -/
theorem clear (m R M F C : Nat) (pos : 0<M)
    (bound : ∀L,2*R≤L*M → m^4*F≤C*((2*L+1)*(2*m)+4*m^3)) :
    m^3*(M*F)≤(8*R+6*M+4*m^2*M)*C := by
  rcases Decidable.em (m=0) with empty|ne
  · simp [empty]
  · let L := (2*R)/M+1
    have step : (2*R/M+1)*M=M*(2*R/M)+M := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (2*R/M) M]
    have qr := Nat.mod_add_div (2*R) M
    have remLt := Nat.mod_lt (2*R) pos
    have hi : L*M≤2*R+M := by change (2*R/M+1)*M≤_; rw [step]; omega
    have lo : 2*R≤L*M := by change 2*R≤(2*R/M+1)*M; rw [step]; omega
    have lhs := Nat.mul_le_mul_right M (bound L lo)
    have tot : ((2*L+1)*(2*m)+4*m^3)*M ≤ (8*R+6*M+4*m^2*M)*m := by
      calc
        ((2*L+1)*(2*m)+4*m^3)*M = 4*m*(L*M)+2*m*M+4*m^3*M := by grind
        _ ≤ 4*m*(2*R+M)+2*m*M+4*m^3*M :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (4*m) hi) _) _
        _ = (8*R+6*M+4*m^2*M)*m := by grind
    apply Nat.le_of_mul_le_mul_right (c:=m)
    · calc
        m^3*(M*F)*m = m^4*F*M := by grind
        _ ≤ C*((2*L+1)*(2*m)+4*m^3)*M := lhs
        _ = C*(((2*L+1)*(2*m)+4*m^3)*M) := Nat.mul_assoc _ _ _
        _ ≤ C*((8*R+6*M+4*m^2*M)*m) := Nat.mul_le_mul_left _ tot
        _ = (8*R+6*M+4*m^2*M)*C*m := by ac_rfl
    · omega

theorem subrow (rs : List (Residues Nat)) (sites : List Nat) (nd : sites.Nodup)
    (unique : ListTripleBridge.Unique (fun x => x∈sites))
    (std : ∀r∈rs,∀x∈sites,Standard r x) (origin R : Nat)
    (diam : ∀x∈sites,origin≤x ∧ x≤origin+R) :
    sites.length^3*(period rs*factors (axes rs))≤
      (8*R+6*period rs+4*sites.length^2*period rs)*cost rs :=
  clear _ _ _ _ _ (period_positive rs) (fun L span =>
    finite_sieve rs sites nd unique std origin R L diam (period_positive rs) span)

/-- An explicit rational majorant for the reciprocal cube root of h/l. -/
theorem root_certificate (h l : Nat) (below : l≤h) : l*(3*h)^3≤h*(2*h+l)^3 := by
  let x := h-l
  have eq : h=l+x := by omega
  have id (x l : Nat) : (l+x)*(2*(l+x)+l)^3=l*(3*(l+x))^3+(l+x)*x^2*(8*(l+x)+l) := by grind
  rw [eq,id]
  omega

theorem linear (m U h l den num : Nat) (pos : 0<h) (size : m^3*h≤U^3*l)
    (cert : l*den^3≤h*num^3) : m*den≤U*num := by
  have both : (m*den)^3*h≤(U*num)^3*h := by
    calc
      (m*den)^3*h = (m^3*h)*den^3 := by grind
      _ ≤ (U^3*l)*den^3 := Nat.mul_le_mul_right _ size
      _ = U^3*(l*den^3) := Nat.mul_assoc _ _ _
      _ ≤ U^3*(h*num^3) := Nat.mul_le_mul_left _ cert
      _ = (U*num)^3*h := by grind
  have powers := Nat.le_of_mul_le_mul_right both pos
  exact (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp powers

end Erdos41.PaletteCubicClearing
#print axioms Erdos41.PaletteCubicClearing.subrow
#print axioms Erdos41.PaletteCubicClearing.root_certificate
#print axioms Erdos41.PaletteCubicClearing.linear
