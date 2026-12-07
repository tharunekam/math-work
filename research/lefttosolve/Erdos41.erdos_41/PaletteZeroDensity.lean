module
prelude
public import PalettePhysicalEnergy
public import Init.GrindInstances.Ring.Nat
public import Init.GrindInstances.ToInt

@[expose] public section
namespace Erdos41.PaletteZeroDensity
open HereditaryPaletteEnergy PalettePeriods PaletteProductTest PaletteGridNorm PalettePhysicalEnergy

private theorem ceiling (R M : Nat) (pos : 0<M) :
    let L := 2*R/M+1
    2*R≤L*M ∧ L*M≤2*R+M := by
  have qr := Nat.mod_add_div (2*R) M
  have lt := Nat.mod_lt (2*R) pos
  change 2*R≤(2*R/M+1)*M ∧ (2*R/M+1)*M≤2*R+M
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (2*R/M) M]
  omega

theorem price (m D R M f c : Nat) (pos : 0<M) (large : 10*M≤m) (cap : R≤D*m^3)
    (sieve : ∀L,2*R≤L*M → m^4*f≤c*((2*L+1)*(2*m)+4*m^3)) :
    M*f≤(8*D+1)*c := by
  let L := 2*R/M+1
  obtain ⟨low,hi⟩ := ceiling R M pos
  have use := sieve L low
  have lm : L*M≤2*(D*m^3)+M := Nat.le_trans hi
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 cap) M)
  have one : 1≤m := by omega
  have two : m≤m*m := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right m one
  have three : m≤m^3 := by
    have m2 := Nat.mul_le_mul_right m two
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using Nat.le_trans two m2
  have minor : 6*m*M+4*m^3*M≤m^4 := by
    calc
      6*m*M+4*m^3*M ≤ 6*m^3*M+4*m^3*M := Nat.add_le_add_right
        (Nat.mul_le_mul_right M (Nat.mul_le_mul_left 6 three)) _
      _ = m^3*(10*M) := by grind
      _ ≤ m^3*m := Nat.mul_le_mul_left _ large
      _ = m^4 := by simp only [Nat.pow_succ]
  have total : ((2*L+1)*(2*m)+4*m^3)*M≤(8*D+1)*m^4 := by
    calc
      ((2*L+1)*(2*m)+4*m^3)*M = 4*m*(L*M)+2*m*M+4*m^3*M := by grind
      _ ≤ 4*m*(2*(D*m^3)+M)+2*m*M+4*m^3*M :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (4*m) lm) _) _
      _ = 8*D*m^4+(6*m*M+4*m^3*M) := by grind
      _ ≤ 8*D*m^4+m^4 := Nat.add_le_add_left minor _
      _ = (8*D+1)*m^4 := by grind
  have product : (M*f)*m^4 ≤ ((8*D+1)*c)*m^4 := by
    calc
      (M*f)*m^4 = (m^4*f)*M := by ac_rfl
      _ ≤ (c*((2*L+1)*(2*m)+4*m^3))*M := Nat.mul_le_mul_right M use
      _ = c*(((2*L+1)*(2*m)+4*m^3)*M) := Nat.mul_assoc _ _ _
      _ ≤ c*((8*D+1)*m^4) := Nat.mul_le_mul_left _ total
      _ = ((8*D+1)*c)*m^4 := by ac_rfl
  exact Nat.le_of_mul_le_mul_right product (Nat.pow_pos (by omega))

theorem period_positive (rs : List (Residues Nat)) : 0<period rs := by
  induction rs with
  | nil => exact Nat.zero_lt_one
  | cons r rs ih => exact Nat.lcm_pos (Nat.zero_lt_succ _) ih

def cost (rs : List (Residues Nat)) : Nat := (supports (axes rs))^2*nonzeroBins (axes rs)

def UnboundedLoss (P : Nat → Prop) : Prop :=
  ∀D : Nat, ∃ rs : List (Residues Nat),
    (∀r∈rs,∀x,P x → Standard r x) ∧
    (8*D+1)*cost rs < period rs*factors (axes rs)

/-- Ordinary B3 plus arbitrarily large hereditary residue loss forces the
normalized counting cube to vanish. This bounds every sufficiently late
finite subrow, not just a chosen subsequence of physical cutoffs. -/
theorem eventually_below (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (loss : UnboundedLoss P) (D : Nat) :
    ∃ B : Nat, ∀N, B≤N → ∀sites : List Nat, sites.Nodup →
      (∀x∈sites,P x ∧ x≤N) → D*sites.length^3<N := by
  obtain ⟨rs,standard,strict⟩ := loss D
  let M := period rs
  refine ⟨D*(10*M)^3+1,?_⟩
  intro N late sites nd valid
  have pos := period_positive rs
  rcases Decidable.em (10*M≤sites.length) with enough|small
  · rcases Decidable.em (D*sites.length^3<N) with done|bad
    · exact done
    · have all : ListTripleBridge.Unique (fun x => x∈sites) := by
        intro u v hu hv
        exact unique u v (fun x h => (valid x (hu x h)).1)
          (fun x h => (valid x (hv x h)).1)
      have cap : N≤D*sites.length^3 := by omega
      have fail := price sites.length D N M (factors (axes rs)) (cost rs) pos enough cap
        (fun L hL => finite_sieve rs sites nd all
          (fun r hr x hx => standard r hr x (valid x hx).1) 0 N L
          (fun x hx => ⟨Nat.zero_le _,by simpa only [Nat.zero_add] using (valid x hx).2⟩)
          pos hL)
      change M*factors (axes rs)≤(8*D+1)*cost rs at fail
      exact False.elim (Nat.not_lt_of_ge fail strict)
  · have bound : sites.length≤10*M := by omega
    have pow := Nat.pow_le_pow_left bound 3
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left D pow) (by omega)

end Erdos41.PaletteZeroDensity
#print axioms Erdos41.PaletteZeroDensity.price
#print axioms Erdos41.PaletteZeroDensity.eventually_below
