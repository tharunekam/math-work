prelude
import PhaseDeletion

namespace W388GapPersistence

private theorem reflect_ordinary {M a b : Nat} (pos : 0 < a) (gap : IsGap M a b) :
    IsGap M (M-b) (M-a) := by
  have ab := gap.1
  have bm := gap.2.1
  have refl (n : Nat) (h : n ≤ M) : M.Coprime (M-n) ↔ M.Coprime n := by
    simp only [Nat.Coprime,Nat.gcd_self_sub_right h]
  refine ⟨by omega,by omega,(refl b (by omega)).mpr gap.2.2.2.1,
    (refl a (by omega)).mpr gap.2.2.1,?_⟩
  intro z lo hi cop
  exact gap.2.2.2.2 (M-z) (by omega) (by omega) ((refl z (by omega)).mpr cop)

private theorem seam_units {m q k : Nat} (old : m ∣ k) (three : 3 ≤ q)
    (above : q < k) (unit : ∀ x, (¬q ∣ x) → q.Coprime x)
    (hit : q ∣ k+1) (fresh : m.Coprime q) :
    (m*q).Coprime (k-1) ∧ (m*q).Coprime (k+q) := by
  have noMinus : ¬q ∣ k-1 := by
    intro divides
    have d := Nat.dvd_sub hit divides
    have eq : k+1-(k-1)=2 := by omega
    have := Nat.le_of_dvd (by decide : 0 < 2) (eq ▸ d : q ∣ 2)
    omega
  have noQ : ¬q ∣ k+q := by
    intro divides
    have d := Nat.dvd_sub divides (Nat.dvd_refl q)
    have eq : k+q-q=k := by omega
    have dk : q ∣ k := eq ▸ d
    have e := Nat.dvd_sub hit dk
    have eq1 : k+1-k=1 := by omega
    have := Nat.eq_one_of_dvd_one (eq1 ▸ e : q ∣ 1)
    omega
  have minus : m.Coprime (k-1) := by
    simp only [Nat.Coprime,Nat.gcd_sub_left_right_of_dvd m (by omega : 1 ≤ k) old,Nat.gcd_one_right]
  have plus : m.Coprime (k+q) := by
    simpa only [Nat.Coprime,Nat.gcd_add_left_right_of_dvd q old] using fresh
  exact ⟨minus.mul_left (unit _ noMinus),plus.mul_left (unit _ noQ)⟩

/-- In a nontrivial internal copy at a multiple k of the old wheel,
    deleting k+1 makes the next survivor k+q when q is the first
    nontrivial integer coprime to the old wheel. -/
theorem seam_deleted_right {m q k : Nat} (m2 : 2 ≤ m) (three : 3 ≤ q)
    (start : q < k) (stop : k+q < m*q) (old : m ∣ k) (hit : q ∣ k+1)
    (fresh : m.Coprime q) (unit : ∀ x, (¬q ∣ x) → q.Coprime x)
    (first : ∀ r, 2 ≤ r → r < q → ¬m.Coprime r) :
    IsGap (m*q) (k-1) (k+q) := by
  have ends := seam_units old three start unit hit fresh
  refine ⟨by omega,stop,ends.1,ends.2,?_⟩
  intro z lo hi cop
  have munit := (Nat.coprime_mul_iff_left.mp cop).1
  have qunit := (Nat.coprime_mul_iff_left.mp cop).2
  by_cases center : z=k
  · have := munit.eq_one_of_dvd (center.symm ▸ old)
    omega
  by_cases edge : z=k+1
  · have := qunit.eq_one_of_dvd (edge.symm ▸ hit)
    omega
  let r := z-k
  have eq : k+r=z := by dsimp [r]; omega
  have un : m.Coprime (k+r) := eq.symm ▸ munit
  have reduced : m.Coprime r := by
    simpa only [Nat.Coprime,Nat.gcd_add_left_right_of_dvd r old] using un
  exact first r (by dsimp [r]; omega) (by dsimp [r]; omega) reduced

/-- Reflection gives the other exceptional copy. -/
theorem seam_deleted_left {m q k : Nat} (m2 : 2 ≤ m) (three : 3 ≤ q)
    (start : q < k) (stop : k+q < m*q) (old : m ∣ k) (hit : q ∣ k-1)
    (fresh : m.Coprime q) (unit : ∀ x, (¬q ∣ x) → q.Coprime x)
    (first : ∀ r, 2 ≤ r → r < q → ¬m.Coprime r) :
    IsGap (m*q) (k-q) (k+1) := by
  let M := m*q
  have md : m ∣ M := Nat.dvd_mul_right _ _
  have qd : q ∣ M := Nat.dvd_mul_left _ _
  have od : m ∣ M-k := Nat.dvd_sub md old
  have hd : q ∣ M-k+1 := by
    have eq : M-(k-1) = M-k+1 := by dsimp [M]; omega
    exact eq ▸ Nat.dvd_sub qd hit
  have g := seam_deleted_right m2 three (by dsimp [M]; omega : q < M-k)
    (by dsimp [M]; omega : M-k+q < m*q) od hd fresh unit first
  have back := reflect_ordinary (by dsimp [M]; omega : 0 < M-k-1) g
  have l : m*q-(M-k+q)=k-q := by dsimp [M]; omega
  have r : m*q-(M-k-1)=k+1 := by dsimp [M]; omega
  simpa only [l,r] using back

/-- Every other internal seam is flanked by two surviving neighbors. -/
theorem seam_both_survive {m q k : Nat} (m2 : 2 ≤ m) (start : 0 < k)
    (stop : k+1 < m*q) (old : m ∣ k)
    (left : ¬q ∣ k-1) (right : ¬q ∣ k+1) (unit : ∀ x, (¬q ∣ x) → q.Coprime x) :
    IsGap (m*q) (k-1) (k+1) := by
  have a : m.Coprime (k-1) := by
    simp only [Nat.Coprime,Nat.gcd_sub_left_right_of_dvd m start old,Nat.gcd_one_right]
  have b : m.Coprime (k+1) := by
    simp only [Nat.Coprime,Nat.gcd_add_left_right_of_dvd 1 old,Nat.gcd_one_right]
  refine ⟨by omega,stop,a.mul_left (unit _ left),b.mul_left (unit _ right),?_⟩
  intro z lo hi cop
  have eq : z=k := by omega
  have := (Nat.coprime_mul_iff_left.mp cop).1.eq_one_of_dvd (eq.symm ▸ old)
  omega

#print axioms seam_deleted_right
#print axioms seam_deleted_left
#print axioms seam_both_survive

end W388GapPersistence
