module
prelude
public import FrontierMinimax

@[expose] public section
namespace Erdos41.FrontierRationalMinimax

/-- This denominator is divisible by the cube of every one-based rank in the row. -/
def common : Nat → Nat
  | 0 => 1
  | n+1 => common n*(n+1)^3

theorem common_pos (n : Nat) : 0<common n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.pow_pos (Nat.succ_pos _))

theorem cube_divides (n i : Nat) (hi : i<n) : (i+1)^3 ∣ common n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i=n
    · subst i
      exact ⟨common n,Nat.mul_comm _ _⟩
    · obtain ⟨u,hu⟩ := ih (by omega)
      exact ⟨u*(n+1)^3,by simp only [common,hu,Nat.mul_assoc]⟩

private theorem drop_unit (p q c a : Nat) (hq : 0<q) (dc : c∣q)
    (lt : q*a<p*c) : a≤(p-1)*c/q := by
  obtain ⟨k,eq⟩ := dc
  have smaller : (k*a)*c<p*c := by simpa [eq,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using lt
  have sk : k*a≤p-1 := by have := Nat.lt_of_mul_lt_mul_right smaller; omega
  apply (Nat.le_div_iff_mul_le hq).mpr
  simpa [eq,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right c sk

/-- Every increasing B₃ row meets or exceeds the optimal rational ratio at
a coordinate when the denominator is divisible by all rank cubes. -/
theorem lower (q n : Nat) (hq : 0<q) (hn : 0<n) (divides : ∀i, i<n → (i+1)^3 ∣ q)
    (f : Fin n → Nat) (strict : ∀i j, i<j → f i<f j)
    (hB : PrefixTransplant.B3 (fun x => ∃i, f i=x)) :
    ∃i, FrontierMinimax.numerator q n*(i.val+1)^3≤q*f i := by
  classical
  let p := FrontierMinimax.numerator q n
  apply Classical.byContradiction
  intro no
  have small (i : Fin n) : q*f i<p*(i.val+1)^3 := Nat.lt_of_not_ge (fun h => no ⟨i,h⟩)
  have hp : 0<p := by
    have h := small ⟨0,hn⟩
    change q*f ⟨0,hn⟩<p*(0+1)^3 at h
    simpa using Nat.lt_of_le_of_lt (Nat.zero_le _) h
  let g : (i : Fin n) → Fin (FrontierMinimax.deadline q (p-1) (i.val+1)+1) :=
    fun i => ⟨f i,Nat.lt_succ_of_le (drop_unit p q _ (f i) hq (divides i.val i.isLt) (small i))⟩
  have hit : FrontierIndex.ExistsRow (FrontierMinimax.deadline q (p-1)) n := ⟨g,strict,hB⟩
  have bad : p≤p-1 := (FrontierMinimax.numerator_iff q n _ hq).mpr hit
  omega

/-- The minimizing row attains its ratio exactly at an actual coordinate. -/
theorem attained (q n : Nat) (hq : 0<q) (hn : 0<n)
    (divides : ∀i, i<n → (i+1)^3 ∣ q) :
    ∃ f : Fin n → Nat, (∀i j, i<j → f i<f j) ∧
      PrefixTransplant.B3 (fun x => ∃i, f i=x) ∧
      (∀i, q*f i≤FrontierMinimax.numerator q n*(i.val+1)^3) ∧
      ∃i, q*f i=FrontierMinimax.numerator q n*(i.val+1)^3 := by
  let p := FrontierMinimax.numerator q n
  obtain ⟨f,strict,hb⟩ := (FrontierMinimax.numerator_iff q n p hq).mp (Nat.le_refl _)
  let g : Fin n → Nat := fun i => (f i).val
  have bounds (i : Fin n) : q*g i≤p*(i.val+1)^3 := by
    have h := Nat.le_of_lt_succ (f i).isLt
    simpa only [Nat.mul_comm (g i) q] using
      (Nat.le_div_iff_mul_le hq).mp (show g i≤p*(i.val+1)^3/q from h)
  obtain ⟨i,lo⟩ := lower q n hq hn divides g strict hb
  exact ⟨g,strict,hb,bounds,i,Nat.le_antisymm (bounds i) lo⟩

/-- An actual rational minimax is attained at every positive finite rank. -/
theorem canonical_attained (n : Nat) (hn : 0<n) :
    ∃ f : Fin n → Nat, (∀i j, i<j → f i<f j) ∧
      PrefixTransplant.B3 (fun x => ∃i, f i=x) ∧
      (∀i, common n*f i≤FrontierMinimax.numerator (common n) n*(i.val+1)^3) ∧
      ∃i, common n*f i=FrontierMinimax.numerator (common n) n*(i.val+1)^3 :=
  attained _ _ (common_pos n) hn (cube_divides n)

/-- For positive ranks the canonical exact rational minimax is monotone. -/
theorem monotone (n m : Nat) (hn : 0<n) (nm : n≤m) :
    FrontierMinimax.numerator (common n) n * common m ≤
      FrontierMinimax.numerator (common m) m * common n := by
  obtain ⟨f,strict,hB,upper,_⟩ := canonical_attained m (Nat.lt_of_lt_of_le hn nm)
  let cast (i : Fin n) : Fin m := ⟨i.val,Nat.lt_of_lt_of_le i.isLt nm⟩
  let g := fun i : Fin n => f (cast i)
  have sub (a : Nat) (h : ∃i, g i=a) : ∃ j, f j=a := by
    obtain ⟨i,rfl⟩ := h
    exact ⟨cast i,rfl⟩
  have valid : PrefixTransplant.B3 (fun a => ∃i,g i=a) := by
    intro l r hl hr
    exact hB l r (fun a ha => sub a (hl a ha)) (fun a ha => sub a (hr a ha))
  obtain ⟨i,lo⟩ := lower (common n) n (common_pos n) hn (cube_divides n) g
    (fun i j h => strict (cast i) (cast j) h) valid
  have hi := upper (cast i)
  let c := (i.val+1)^3
  change FrontierMinimax.numerator (common n) n*c≤common n*g i at lo
  change common m*g i≤FrontierMinimax.numerator (common m) m*c at hi
  have h : (FrontierMinimax.numerator (common n) n*common m)*c≤
      (FrontierMinimax.numerator (common m) m*common n)*c := calc
    _ = (FrontierMinimax.numerator (common n) n*c)*common m := by ac_rfl
    _ ≤ (common n*g i)*common m := Nat.mul_le_mul_right _ lo
    _ = (common m*g i)*common n := by ac_rfl
    _ ≤ (FrontierMinimax.numerator (common m) m*c)*common n := Nat.mul_le_mul_right _ hi
    _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (Nat.succ_pos _))

/-- The infinite conjecture's finite obstruction is equivalent to unboundedness
of the exact attained rational minima. -/
theorem unbounded_iff :
    (∀D : Nat, ∃n : Nat, FrontierCandidates.empty (fun i => D*i^3) n 0 []=true) ↔
      ∀D : Nat, ∃n : Nat, D*common n<FrontierMinimax.numerator (common n) n := by
  have agree (D n : Nat) : FrontierCandidates.empty (fun i => D*i^3) n 0 []=true ↔
      D*common n<FrontierMinimax.numerator (common n) n := by
    have eq : FrontierMinimax.deadline (common n) (D*common n)=(fun i => D*i^3) := by
      funext i
      change (D*common n*i^3)/(common n)=_
      rw [show D*common n*i^3=common n*(D*i^3) by ac_rfl,Nat.mul_div_cancel_left _ (common_pos n)]
    rw [FrontierIndex.empty_iff,← Nat.not_le,← eq]
    exact not_congr (FrontierMinimax.numerator_iff _ _ _ (common_pos n)).symm
  simp only [agree]

end Erdos41.FrontierRationalMinimax
#print axioms Erdos41.FrontierRationalMinimax.canonical_attained
#print axioms Erdos41.FrontierRationalMinimax.monotone
#print axioms Erdos41.FrontierRationalMinimax.unbounded_iff
