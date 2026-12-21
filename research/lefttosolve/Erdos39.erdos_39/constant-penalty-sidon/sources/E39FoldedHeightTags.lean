import E39ThreeStrideTags
import Mathlib.Data.Nat.ModEq

namespace DenseSidon.MixedRadix.IndexTwelveTags

/-- The last class is a complete residue system modulo M. Its upper part
is moved upward by M*h, creating two narrow disjoint intervals. -/
def folded (M h r : ℕ) : ℕ := if r<h then r else M*h+r

def foldedCode (M h i r : ℕ) : ℕ :=
  if i=0 then h*r else if i=1 then M*r else folded M h r

def GoodThree (M : ℕ) (f : Fin 3 → Fin M → ℕ) : Prop :=
  (∀ i a, f i a≤M*(M-1)) ∧
  ∀ i j, i≠j → ∀ a b c d, f i a+f j b=f i c+f j d → a=c ∧ b=d

instance (M : ℕ) (f : Fin 3 → Fin M → ℕ) : Decidable (GoodThree M f) := by
  unfold GoodThree
  infer_instance

private theorem digit_cancel {h x y z t : ℕ} (hp : 0<h) (hy : y<h) (ht : t<h)
    (eq : h*x+y=h*z+t) : x=z ∧ y=t := by
  have rem := congrArg (fun a => a%h) eq
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt ht] at rem
  exact ⟨Nat.eq_of_mul_eq_mul_left hp (by omega),rem⟩

private theorem folded_mod {M h r : ℕ} (hr : r<M) : folded M h r%M=r := by
  unfold folded
  split_ifs <;> simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]

private theorem step_fold {M h x y z t : ℕ} (hp : 0<h) (half : M≤2*h)
    (hx : x<M) (hy : y<M) (hz : z<M) (ht : t<M)
    (eq : h*x+folded M h y=h*z+folded M h t) : x=z ∧ y=t := by
  have below (p r : ℕ) (p0 : p<M) (r0 : r<h) : h*p+r<M*h := calc
    _ < h*p+h := Nat.add_lt_add_left r0 _
    _ = h*(p+1) := by ring
    _ ≤ h*M := Nat.mul_le_mul_left _ (by omega)
    _ = _ := Nat.mul_comm _ _
  by_cases a : y<h <;> by_cases b : t<h
  · simp only [folded,if_pos a,if_pos b] at eq
    exact digit_cancel hp a b eq
  · simp only [folded,if_pos a,if_neg b] at eq
    have low := below x y hx a
    omega
  · simp only [folded,if_neg a,if_pos b] at eq
    have low := below z t hz b
    omega
  · simp only [folded,if_neg a,if_neg b] at eq
    have reduced : h*x+(y-h)=h*z+(t-h) := by omega
    obtain ⟨xz,rt⟩ := digit_cancel hp (by omega : y-h<h) (by omega : t-h<h) reduced
    exact ⟨xz,by omega⟩

private theorem step_pair {M h x y z t : ℕ} (cop : Nat.Coprime M h)
    (hx : x<M) (hz : z<M) (eq : h*x+M*y=h*z+M*t) : x=z ∧ y=t := by
  have r := congrArg (fun n => n%M) eq
  simp only [Nat.add_mul_mod_self_left] at r
  have e := (Nat.ModEq.cancel_left_of_coprime cop (show h*x≡h*z [MOD M] from r)).eq_of_lt_of_lt hx hz
  have mp : 0<M := by omega
  subst z
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left mp (by omega)⟩

private theorem increasing_fold {M h i j x y z t : ℕ} (hp : 0<h) (half : M≤2*h)
    (cop : Nat.Coprime M h) (ij : i<j) (hi : j<3)
    (hx : x<M) (hy : y<M) (hz : z<M) (ht : t<M)
    (eq : foldedCode M h i x+foldedCode M h j y=foldedCode M h i z+foldedCode M h j t) :
    x=z ∧ y=t := by
  have cs : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by omega
  rcases cs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact step_pair cop hx hz eq
  · exact step_fold hp half hx hy hz ht eq
  · change M*x+folded M h y=M*z+folded M h t at eq
    have rem := congrArg (fun n => n%M) eq
    simp only [Nat.mul_add_mod_self_left,folded_mod hy,folded_mod ht] at rem
    subst t
    exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0<M) (by omega),rfl⟩

theorem folded_good {M h : ℕ} (hp : 0<h) (room : h+2≤M) (half : M≤2*h)
    (cop : Nat.Coprime M h) : GoodThree M (fun i r => foldedCode M h i.val r.val) := by
  constructor
  · intro i r
    have r0 := r.isLt
    have high := Nat.mul_le_mul_left M (show h+1≤M-1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at high
    have a := Nat.mul_le_mul (show h≤M by omega) (show r.val≤M-1 by omega)
    have b := Nat.mul_le_mul_left M (show r.val≤M-1 by omega)
    unfold foldedCode folded
    dsimp only
    split_ifs <;> omega
  · intro i j ne a b c d eq
    have neq : i.val≠j.val := fun e => ne (Fin.ext e)
    rcases lt_or_gt_of_ne neq with lt|gt
    · have q := increasing_fold hp half cop lt j.isLt a.isLt b.isLt c.isLt d.isLt eq
      exact ⟨Fin.ext q.1,Fin.ext q.2⟩
    · have rev : foldedCode M h j.val b.val+foldedCode M h i.val a.val=
          foldedCode M h j.val d.val+foldedCode M h i.val c.val := by simpa only [Nat.add_comm] using eq
      have q := increasing_fold hp half cop gt i.isLt b.isLt a.isLt d.isLt c.isLt rev
      exact ⟨Fin.ext q.2,Fin.ext q.1⟩

private theorem cop_shift {M h : ℕ} (step : 2*h=M+1 ∨ 2*h=M+2 ∨ 2*h=M+4)
    (parity : 2*h=M+1 ∨ h%2=1) : Nat.Coprime M h := by
  let g := Nat.gcd M h
  have gm : g∣M := Nat.gcd_dvd_left _ _
  have gh : g∣h := Nat.gcd_dvd_right _ _
  have delta := Nat.dvd_sub (dvd_mul_of_dvd_right gh 2) gm
  change g=1
  by_cases one : 2*h=M+1
  · rw [show 2*h-M=1 by omega] at delta
    exact Nat.eq_one_of_dvd_one delta
  · have odd : h%2=1 := by omega
    have four : g∣4 := by
      rcases step with e|e|e
      · contradiction
      · rw [show 2*h-M=2 by omega] at delta
        exact delta.trans (by decide : 2∣4)
      · rwa [show 2*h-M=4 by omega] at delta
    have le := Nat.le_of_dvd (by decide : 0<4) four
    have classify : ∀ z : Fin 5, z.val∣4 → z.val=1 ∨ 2∣z.val := by decide
    rcases classify ⟨g,by omega⟩ four with e|e
    · exact e
    · have impossible := e.trans gh
      omega

private theorem width_exists {M : ℕ} (hm : 5≤M) (six : M≠6) :
    ∃ h, 0<h ∧ h+2≤M ∧ M≤2*h ∧ Nat.Coprime M h := by
  by_cases odd : M%2=1
  · refine ⟨(M+1)/2,by omega,by omega,by omega,cop_shift (Or.inl (by omega)) (Or.inl (by omega))⟩
  · by_cases four : M%4=0
    · refine ⟨M/2+1,by omega,by omega,by omega,cop_shift (Or.inr (Or.inl (by omega))) (Or.inr (by omega))⟩
    · refine ⟨M/2+2,by omega,by omega,by omega,cop_shift (Or.inr (Or.inr (by omega))) (Or.inr (by omega))⟩

private def fourCode (i : Fin 3) (r : Fin 4) : ℕ :=
  match i.val, r.val with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 5 | 0, 3 => 7
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 10 | 1, 3 => 11
  | 2, 0 => 0 | 2, 1 => 4 | 2, 2 => 8 | 2, 3 => 12
  | _, _ => 0
private def sixCode (i : Fin 3) (r : Fin 6) : ℕ :=
  match i.val, r.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 14 | 0, 3 => 15 | 0, 4 => 28 | 0, 5 => 29
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 4 | 1, 3 => 7 | 1, 4 => 9 | 1, 5 => 11
  | 2, 0 => 0 | 2, 1 => 6 | 2, 2 => 12 | 2, 3 => 18 | 2, 4 => 24 | 2, 5 => 30
  | _, _ => 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem four_ok : GoodThree 4 fourCode := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem six_ok : GoodThree 6 sixCode := by decide

/-- A general nonlinear construction improves the exact three-progression
radix for every M≥4. Every pair of different height colors decodes in
a single nonnegative digit of radix 2M(M−1)+1. -/
theorem better_three_codes {M : ℕ} (hm : 4≤M) :
    ∃ f : Fin 3 → Fin M → ℕ, GoodThree M f := by
  by_cases four : M=4
  · subst M
    exact ⟨fourCode,four_ok⟩
  by_cases six : M=6
  · subst M
    exact ⟨sixCode,six_ok⟩
  obtain ⟨h,hp,room,half,cop⟩ := width_exists (by omega : 5≤M) six
  exact ⟨_,folded_good hp room half cop⟩

end DenseSidon.MixedRadix.IndexTwelveTags
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.folded_good
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.better_three_codes
