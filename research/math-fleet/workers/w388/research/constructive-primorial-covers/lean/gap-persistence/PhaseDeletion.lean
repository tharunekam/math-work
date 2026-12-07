prelude
import AdjacentFusion

namespace W388GapPersistence

/-- Nonnegative distance of two sites; divisibility by the new prime
    expresses congruence without choosing an orientation. -/
def separation (a b : Nat) : Nat :=
  if a ≤ b then b-a else a-b

private theorem hit_iff_separation {q b offset : Nat} (hit : q ∣ b+offset) (x : Nat) :
    q ∣ x+offset ↔ q ∣ separation b x := by
  by_cases h : b ≤ x
  · have eq : x+offset-(b+offset)=x-b := by omega
    have cmp : b+offset ≤ x+offset := by omega
    simpa only [separation,if_pos h,eq] using (Nat.dvd_sub_iff_left cmp hit).symm
  · have eq : b+offset-(x+offset)=b-x := by omega
    have cmp : x+offset ≤ b+offset := by omega
    simpa only [separation,if_neg h,eq] using (Nat.dvd_sub_iff_right cmp hit).symm

/-- A single hit identifies every survivor and deletion in that same
    translate. The point x can be in any old gap or anywhere else. -/
theorem unit_at_selected_copy {m q b offset : Nat} (period : m ∣ offset)
    (two : 2 ≤ q) (unit : ∀ x, (¬ q ∣ x) → q.Coprime x)
    (hit : q ∣ b+offset) (x : Nat) :
    (m*q).Coprime (x+offset) ↔ m.Coprime x ∧ ¬q ∣ separation b x := by
  obtain ⟨i,rfl⟩ := period
  have eq : m*i=i*m := Nat.mul_comm _ _
  have old : m.Coprime (x+m*i) ↔ m.Coprime x := by
    simp only [eq,Nat.Coprime,Nat.gcd_add_mul_right_right]
  have fresh : q.Coprime (x+m*i) ↔ ¬q ∣ x+m*i := by
    constructor
    · intro cop divides
      have := cop.eq_one_of_dvd divides
      omega
    · exact unit _
  rw [Nat.coprime_mul_iff_left,old,fresh,hit_iff_separation hit x]

/-- An exact characterization for any number of consecutive old gaps
    in the selected copy. Both endpoints must survive and every old unit
    between them must occupy the deleted residue class. -/
theorem selected_copy_isGap_iff {m q a c b i : Nat} (ac : a < c) (cm : c < m)
    (copy : i < q) (two : 2 ≤ q) (unit : ∀ x, (¬ q ∣ x) → q.Coprime x)
    (hit : q ∣ b+i*m) :
    IsGap (m*q) (a+i*m) (c+i*m) ↔
      m.Coprime a ∧ m.Coprime c ∧ ¬q ∣ separation b a ∧ ¬q ∣ separation b c ∧
      ∀ x, a < x → x < c → m.Coprime x → q ∣ separation b x := by
  have period : m ∣ i*m := Nat.dvd_mul_left _ _
  have lift := unit_at_selected_copy period two unit hit
  constructor
  · intro g
    have l := (lift a).mp g.2.2.1
    have r := (lift c).mp g.2.2.2.1
    refine ⟨l.1,r.1,l.2,r.2,?_⟩
    intro x lo hi old
    apply Classical.byContradiction
    intro avoids
    exact g.2.2.2.2 (x+i*m) (by omega) (by omega) ((lift x).mpr ⟨old,avoids⟩)
  · rintro ⟨la,rc,ka,kc,middle⟩
    have bound := Nat.mul_le_mul_right m (show i+1 ≤ q by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q m] at bound
    refine ⟨by omega,by omega,(lift a).mpr ⟨la,ka⟩,(lift c).mpr ⟨rc,kc⟩,?_⟩
    intro z lo hi cop
    let x := z-i*m
    have eq : x+i*m=z := by dsimp [x]; omega
    have un := (lift x).mp (eq.symm ▸ cop)
    exact un.2 (middle x (by omega) (by omega) un.1)

#print axioms unit_at_selected_copy
#print axioms selected_copy_isGap_iff

end W388GapPersistence
