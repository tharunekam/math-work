module
prelude
public import Init.Omega
public import Init.RCases
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.ClampedCubicRun

/-- A rational cubic excess at one rank pays for a following interval. -/
theorem interval (a : Nat → Nat) (mono : ∀u v,u≤v → a u≤a v)
    (p q b m j : Nat) (beginning : m≤j)
    (ratio : q*(b+1)^3≤p*b^3) (spike : p*j^3<q*a j) (bpos : 0<b) :
    ∀i,j≤i → i≤j+m/b → i^3<a i := by
  intro i lo hi
  have scaled : i*b≤(b+1)*j := by
    calc i*b ≤ (j+m/b)*b := Nat.mul_le_mul_right _ hi
         _ = j*b+(m/b)*b := Nat.add_mul _ _ _
         _ ≤ j*b+m := Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
         _ ≤ j*b+j := Nat.add_le_add_left beginning _
         _ = (b+1)*j := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm j b]
  have cubed := Nat.pow_le_pow_left scaled 3
  rw [Nat.mul_pow,Nat.mul_pow] at cubed
  have strict : (q*i^3)*b^3 < (q*a j)*b^3 := by
    calc (q*i^3)*b^3 = q*(i^3*b^3) := Nat.mul_assoc _ _ _
         _ ≤ q*((b+1)^3*j^3) := Nat.mul_le_mul_left _ cubed
         _ = (q*(b+1)^3)*j^3 := (Nat.mul_assoc _ _ _).symm
         _ ≤ (p*b^3)*j^3 := Nat.mul_le_mul_right _ ratio
         _ = (p*j^3)*b^3 := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
         _ < (q*a j)*b^3 := Nat.mul_lt_mul_of_pos_right spike (Nat.pow_pos bpos)
  cases Nat.lt_or_ge (i^3) (a i) with
  | inl good => exact good
  | inr bad =>
    have rev := Nat.mul_le_mul_right (b^3)
      (Nat.mul_le_mul_left q (Nat.le_trans (mono j i lo) bad))
    omega

def Shell (a : Nat → Nat) (N p q start : Nat) : Prop :=
  ∀d,start≤d → ∃j,16*d≤j ∧ j≤N*d ∧ p*j^3<q*a j

def Run (a : Nat → Nat) (m factor divisor : Nat) : Prop :=
  ∃j,m≤j ∧ j+j/divisor≤factor*m ∧ ∀i,j≤i → i≤j+j/divisor → i^3<a i

/-- Move a fixed-dilation obstruction to an arbitrary integer starting rank. -/
theorem move (a : Nat → Nat) (mono : ∀u v,u≤v → a u≤a v)
    (N p q start m factor divisor : Nat) (shell : Shell a N p q start)
    (bpos : 0<divisor) (ratio : q*(divisor+1)^3≤p*divisor^3)
    (large : start≤m/16+1) (room : N*(m/16+1)+(N*(m/16+1))/divisor≤factor*m) :
    Run a m factor divisor := by
  obtain ⟨j,lo,hi,price⟩ := shell (m/16+1) large
  have beginning : m≤j := by omega
  have shorter : j/divisor≤(N*(m/16+1))/divisor := Nat.div_le_div_right hi
  exact ⟨j,beginning,by omega,interval a mono p q divisor j j (Nat.le_refl _) ratio price bpos⟩

theorem short (a : Nat → Nat) (mono : ∀u v,u≤v → a u≤a v)
    (shell : Shell a 1760 1001 1000 1024) (m : Nat) (hm : 16384≤m) :
    Run a m 111 3001 :=
  move a mono 1760 1001 1000 1024 m 111 3001 shell (by decide) (by decide) (by omega) (by omega)

theorem medium (a : Nat → Nat) (mono : ∀u v,u≤v → a u≤a v)
    (shell : Shell a 2000 101 100 1024) (m : Nat) (hm : 16384≤m) :
    Run a m 126 301 :=
  move a mono 2000 101 100 1024 m 126 301 shell (by decide) (by decide) (by omega) (by omega)

theorem long (a : Nat → Nat) (mono : ∀u v,u≤v → a u≤a v)
    (shell : Shell a 2000 51 50 4096) (m : Nat) (hm : 65536≤m) :
    Run a m 126 151 :=
  move a mono 2000 51 50 4096 m 126 151 shell (by decide) (by decide) (by omega) (by omega)

end Erdos41.ClampedCubicRun

#print axioms Erdos41.ClampedCubicRun.short
#print axioms Erdos41.ClampedCubicRun.medium
#print axioms Erdos41.ClampedCubicRun.long
