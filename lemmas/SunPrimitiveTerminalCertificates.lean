import lemmas.SunTerminalInterval
import lemmas.SunPowerOrbits

/-! Exact terminal intervals for primitive seven-mod-eight offsets. -/
namespace SunPrimitiveTerminalCertificates

structure Row where
  m : Nat
  residue : Nat
  nine : List Nat
  twentyFive : List Nat

def target (m : Nat) : Nat := if m = 8 then 7 else 0

def valid (A B K : Nat) (w : Row) : Bool :=
  decide (w.m = 8 ∨ w.m ∣ SunTerminalInterval.modulus) &&
  SunPowerOrbits.orbit w.m 9 w.nine && SunPowerOrbits.orbit w.m 25 w.twentyFive &&
  w.nine.all (fun x => w.twentyFive.all (fun y =>
    decide ((A*x+B*y+K*w.residue)%w.m ≠ target w.m)))

private theorem excludes {A B K n b d r : Nat} {w : Row}
    (hn : SunTerminalInterval.modulus ∣ n) (seven : n%8 = 7)
    (split : n=A*9^b+B*25^d+K*r) (checked : valid A B K w = true) (bad : r%w.m = w.residue) : False := by
  obtain ⟨rest, all⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨rest, orb25⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨level, orb9⟩ := Bool.and_eq_true_iff.mp rest
  have nm : n%w.m = target w.m := by
    by_cases h : w.m = 8
    · simpa [target,h] using seven
    · have lev := (of_decide_eq_true level).resolve_left h
      simpa [target,h] using Nat.mod_eq_zero_of_dvd (Nat.dvd_trans lev hn)
  exact SunPowerOrbits.rejects split nm bad orb9 orb25 all

theorem noRow {A B K n b d r : Nat} (ws : List Row)
    (hn : SunTerminalInterval.modulus ∣ n) (seven : n%8 = 7)
    (split : n=A*9^b+B*25^d+K*r) (verified : ws.all (valid A B K) = true) :
    ws.any (fun w => decide (r%w.m = w.residue)) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨w,member,h⟩ := List.any_eq_true.mp hit
  exact excludes hn seven split (List.all_eq_true.mp verified w member) (of_decide_eq_true h)

theorem offsetForm (a b c d : Nat) :
    SunTerminalInterval.offset a b c d = 4^a*9^b+4^c*25^d := by
  simp only [SunTerminalInterval.offset,Nat.mul_pow]
  rw [Nat.pow_right_comm 2 a 2, Nat.pow_right_comm 3 b 2,
    Nat.pow_right_comm 2 c 2, Nat.pow_right_comm 5 d 2]

def pairGood (r : Nat) (pair : Nat × Nat) : Prop :=
  r=pair.1^2+pair.2^2 ∧ 2*r=(pair.1+pair.2)^2+(pair.1-pair.2)^2

instance (r : Nat) (p : Nat × Nat) : Decidable (pairGood r p) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem below {n r a b c d K : Nat} (hn : SunTerminalInterval.modulus ∣ n)
    (h : n=SunTerminalInterval.offset a b c d+K*r) (hm : r%4 = 1) (hb : r<2021) :
    ∃ p : Nat × Nat, pairGood r p := ⟨_, SunTerminalInterval.residualIdentities hn h hm hb⟩

theorem nineMod (b : Nat) : 9^b%8=1 := by
  rw [Nat.pow_mod, show 9%8=1 by decide, Nat.one_pow]

theorem twentyFiveMod (d : Nat) : 25^d%8=1 := by
  rw [Nat.pow_mod, show 25%8=1 by decide, Nat.one_pow]

end SunPrimitiveTerminalCertificates
