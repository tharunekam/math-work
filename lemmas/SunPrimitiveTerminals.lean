import lemmas.SunTerminalInterval
import lemmas.SunPowerOrbits

/-! Exact terminal intervals for primitive seven-mod-eight offsets. -/
namespace SunPrimitiveTerminals

private structure Row where
  m : Nat
  residue : Nat
  nine : List Nat
  twentyFive : List Nat

private def target (m : Nat) : Nat := if m = 8 then 7 else 0

private def valid (A B K : Nat) (w : Row) : Bool :=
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

private theorem noRow {A B K n b d r : Nat} (ws : List Row)
    (hn : SunTerminalInterval.modulus ∣ n) (seven : n%8 = 7)
    (split : n=A*9^b+B*25^d+K*r) (verified : ws.all (valid A B K) = true) :
    ws.any (fun w => decide (r%w.m = w.residue)) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨w,member,h⟩ := List.any_eq_true.mp hit
  exact excludes hn seven split (List.all_eq_true.mp verified w member) (of_decide_eq_true h)

private theorem offsetForm (a b c d : Nat) :
    SunTerminalInterval.offset a b c d = 4^a*9^b+4^c*25^d := by
  simp only [SunTerminalInterval.offset,Nat.mul_pow]
  rw [Nat.pow_right_comm 2 a 2, Nat.pow_right_comm 3 b 2,
    Nat.pow_right_comm 2 c 2, Nat.pow_right_comm 5 d 2]

private def pairGood (r : Nat) (pair : Nat × Nat) : Prop :=
  r=pair.1^2+pair.2^2 ∧ 2*r=(pair.1+pair.2)^2+(pair.1-pair.2)^2

private instance (r : Nat) (p : Nat × Nat) : Decidable (pairGood r p) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem below {n r a b c d K : Nat} (hn : SunTerminalInterval.modulus ∣ n)
    (h : n=SunTerminalInterval.offset a b c d+K*r) (hm : r%4 = 1) (hb : r<2021) :
    ∃ p : Nat × Nat, pairGood r p := ⟨_, SunTerminalInterval.residualIdentities hn h hm hb⟩

private theorem nineMod (b : Nat) : 9^b%8=1 := by
  rw [Nat.pow_mod, show 9%8=1 by decide, Nat.one_pow]

private theorem twentyFiveMod (d : Nat) : 25^d%8=1 := by
  rw [Nat.pow_mod, show 25%8=1 by decide, Nat.one_pow]

namespace MixedNine

private def rows : List Row := [
  ⟨3, 0, [1, 0], [1]⟩,
  ⟨7, 0, [1, 2, 4], [1, 4, 2]⟩,
  ⟨11, 0, [1, 9, 4, 3, 5], [1, 3, 9, 5, 4]⟩,
  ⟨19, 0, [1, 9, 5, 7, 6, 16, 11, 4, 17], [1, 6, 17, 7, 4, 5, 11, 9, 16]⟩,
  ⟨21, 5, [1, 9, 18, 15], [1, 4, 16]⟩,
  ⟨23, 0, [1, 9, 12, 16, 6, 8, 3, 4, 13, 2, 18], [1, 2, 4, 8, 16, 9, 18, 13, 3, 6, 12]⟩,
  ⟨31, 0, [1, 9, 19, 16, 20, 25, 8, 10, 28, 4, 5, 14, 2, 18, 7], [1, 25, 5]⟩,
  ⟨57, 29, [1, 9, 24, 45, 6, 54, 30, 42, 36, 39], [1, 25, 55, 7, 4, 43, 49, 28, 16]⟩]

private theorem checkedRows : rows.all (valid 4 1 2) = true := by decide +kernel

private def word : Nat → Nat
  | 0 => 0x28a40000000ca6000032d16b08aa000072b08b4000000012d00b4000
  | 1 => 0x2ae3a900002ea01ae00000ae40840001ab0000309c00010b4000
  | 2 => 0xbcaaa00004ae00000000000000000092b18b43ae1eb00003894000
  | 3 => 0x10bcf25000000030a400028ac32f00005ae000000008bc72d000012f
  | 4 => 0xb2b0ac0000000000006c052f02c000026b0baa00006ae20b4000
  | 5 => 0xc40004094caa12c11232ab000000000000000d290ec092d00007ae
  | 6 => 0x10c4000000000000000003aa0331000000016c0f2708c40000000131
  | 7 => 0x1ec02b2469000000001b200000b20000daa000000000009ae1ac0000
  | 8 => 0x22c000000004b20000000000000032b0aae00003b218c4000000092f
  | 9 => 0x20c40000000bae000033338ac00000005b208cc00028bc13300cc731
  | 10 => 0x6d000002d05330000b2f42a0000000112700006b210cc000
  | 11 => 0xed0f2b18cccae00000000ad07b2
  | _ => 0
private def pair (k : Nat) : Nat × Nat :=
  let v := word (k/16) >>> (14 * (k%16))
  (v%128,(v/128)%128)

private def entry (k : Nat) : Bool :=
  let r := 4*(k+505)+1
  decide (188 ≤ k) || decide (pairGood r (pair k)) || rows.any (fun w => decide (r%w.m=w.residue))

private def block (t : Nat) : Bool := (List.range 16).all (fun j => entry (16*t+j))

private theorem verified (t : Nat) (ht : t < 12) : block t = true := by
  match t with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | 9 => decide +kernel
  | 10 => decide +kernel
  | 11 => decide +kernel
  | i+12 => omega

/-- Every smaller normalized residual at this offset shape provides both norm identities. -/
theorem terminal {n b d r : Nat} (hn : SunTerminalInterval.modulus ∣ n)
    (seven : n%8=7) (split : n=4*9^b+1*25^d+2*r) (bound : r<2773) :
    ∃ x y : Nat, r=x^2+y^2 ∧ 2*r=(x+y)^2+(x-y)^2 := by
  have h9 := nineMod b
  have h25 := twentyFiveMod d
  have hm : r%4=1 := by omega
  have hp : ∃ p : Nat × Nat, pairGood r p := by
    by_cases hsmall : r<2021
    · apply below (a:=1) (b:=b) (c:=0) (d:=d) (K:=2) hn _ hm hsmall
      simpa only [offsetForm] using split
    let k := r/4-505
    have hk : k < 188 := by dsimp [k]; omega
    have form : 4*(k+505)+1=r := by dsimp [k]; omega
    have ht : k/16 < 12 := by omega
    have good := List.all_eq_true.mp (verified (k/16) ht) (k%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    change entry (16*(k/16)+k%16) = true at good
    rw [show 16*(k/16)+k%16=k by omega] at good
    have blocked := noRow rows hn seven split checkedRows
    unfold entry at good
    simp only [form, blocked, Bool.or_false] at good
    exact ⟨pair k,by simpa [Nat.not_le.mpr hk] using good⟩
  obtain ⟨⟨x,y⟩,h⟩ := hp
  exact ⟨x,y,h⟩

set_option exponentiation.threshold 512 in
/-- The first failing residual occurs for an actual input in the seven-mod-eight stratum. -/
theorem endpoint :
    let n := 4*9^352+1*25^4+2*2773
    SunTerminalInterval.modulus ∣ n ∧ n%8=7 ∧ ∀ x y : Nat, 2*2773 ≠ x^2+y^2 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact SunPrimitiveFinite.excludesNorm (p:=47) (mask:=4626135339999) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MixedNine

end SunPrimitiveTerminals
