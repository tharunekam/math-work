import UBaseFourMass
import TernaryTail

/-! A sharp-order lower bound on the exceptional count for the base-four example. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates.BaseFour

private def ordinaryAppend (s : Finset ℕ) : Finset ℕ :=
  (s.product (range 3)).image fun p => 4*p.1+p.2

private def markAppend (s : Finset ℕ) : Finset ℕ :=
  s.image fun x => 4*x+3

/-- A leading digit in {0,1}, followed by m arbitrary digits, exactly j of them 3. -/
def markedWords : ℕ → ℕ → Finset ℕ
  | 0, 0 => {0,1}
  | 0, _+1 => ∅
  | m+1, 0 => ordinaryAppend (markedWords m 0)
  | m+1, j+1 => ordinaryAppend (markedWords m (j+1)) ∪ markAppend (markedWords m j)

private theorem ordinary_mem {s : Finset ℕ} {z : ℕ} :
    z ∈ ordinaryAppend s ↔ ∃ x ∈ s, ∃ d < 3, 4*x+d=z := by
  constructor
  · intro h
    obtain ⟨⟨x,d⟩,hp,he⟩ := Finset.mem_image.mp h
    obtain ⟨hx,hd⟩ := Finset.mem_product.mp hp
    exact ⟨x,hx,d,Finset.mem_range.mp hd,he⟩
  · rintro ⟨x,hx,d,hd,rfl⟩
    exact Finset.mem_image.mpr ⟨(x,d),Finset.mem_product.mpr ⟨hx,Finset.mem_range.mpr hd⟩,rfl⟩

private theorem append_cards (s t : Finset ℕ) :
    (ordinaryAppend s).card = s.card*3 ∧
    (ordinaryAppend s ∪ markAppend t).card = s.card*3+t.card := by
  have hi : Set.InjOn (fun p : ℕ × ℕ => 4*p.1+p.2) (↑(s.product (range 3)) : Set (ℕ × ℕ)) := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
    have h₁ : i<3 := Finset.mem_range.mp (Finset.mem_product.mp ha).2
    have h₂ : j<3 := Finset.mem_range.mp (Finset.mem_product.mp hb).2
    change 4*a+i=4*b+j at he
    exact Prod.ext (by change a=b; omega) (by change i=j; omega)
  have ho : (ordinaryAppend s).card = s.card*3 := by
    rw [ordinaryAppend,Finset.card_image_of_injOn hi]
    calc
      (s.product (range 3)).card = s.card*(range 3).card := Finset.card_product _ _
      _ = s.card*3 := by rw [Finset.card_range]
  have hinj : Function.Injective (fun x : ℕ => 4*x+3) := by
    intro x y he
    change 4*x+3=4*y+3 at he
    omega
  have hd : Disjoint (ordinaryAppend s) (markAppend t) := by
    apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨x,_,d,hlt,hx⟩ := ordinary_mem.mp h₁
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp h₂
    change 4*y+3=z at hy
    omega
  exact ⟨ho,by rw [Finset.card_union_of_disjoint hd,ho,markAppend,
    Finset.card_image_of_injective _ hinj]⟩

private theorem card_no_marks (m : ℕ) : (markedWords m 0).card=2*3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [markedWords, (append_cards _ ∅).1, ih, pow_succ]
    ring

private theorem card_single_mark (m : ℕ) : (markedWords (m+1) 1).card=2*(m+1)*3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [markedWords,(append_cards _ _).2,ih,card_no_marks,pow_succ]
    ring

/-- Exact number of the two-mark words, including either possible top digit. -/
theorem card_double_marks (m : ℕ) :
    (markedWords (m+2) 2).card=(m+1)*(m+2)*3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [markedWords,(append_cards _ _).2,ih,card_single_mark,pow_succ]
    ring

private theorem marked_bound (m j : ℕ) {z : ℕ} (hz : z ∈ markedWords m j) :
    z < 2*4^m := by
  induction m generalizing z j with
  | zero =>
    cases j with
    | zero => simp [markedWords] at hz; omega
    | succ j => simp [markedWords] at hz
  | succ m ih =>
    have ordinary (i : ℕ) (h : z ∈ ordinaryAppend (markedWords m i)) : z<2*4^(m+1) := by
      obtain ⟨x,hx,d,hd,he⟩ := ordinary_mem.mp h
      have := ih i hx
      rw [pow_succ]
      omega
    cases j with
    | zero => exact ordinary 0 hz
    | succ j =>
      rcases Finset.mem_union.mp hz with h | h
      · exact ordinary (j+1) h
      · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
        change 4*x+3=z at he
        have := ih j hx
        rw [pow_succ]
        omega

private theorem splitSmall (d : ℕ) (h : d < 3) : ∃ a < 2, ∃ b < 2, a+b=d := by
  exact ⟨d/2,by omega,d-d/2,by omega,by omega⟩

private theorem plain_split (m : ℕ) {z : ℕ} (hz : z ∈ markedWords m 0) :
    ∃ u v, Thin u ∧ Thin v ∧ z=u+v := by
  induction m generalizing z with
  | zero =>
    simp only [markedWords, Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨0,0,Thin.zero,Thin.zero,rfl⟩
    · exact ⟨1,0,Thin.digit Thin.zero 1 (by decide),Thin.zero,rfl⟩
  | succ m ih =>
    obtain ⟨x,hx,d,hd,he⟩ := ordinary_mem.mp hz
    obtain ⟨u,v,hu,hv,hxv⟩ := ih hx
    obtain ⟨a,ha,b,hb,hab⟩ := splitSmall d hd
    exact ⟨4*u+a,4*v+b,Thin.digit hu a ha,Thin.digit hv b hb,by omega⟩

private theorem split_one (m : ℕ) {z : ℕ} (hz : z ∈ markedWords m 1) :
    ∃ u v i : ℕ, Thin u ∧ Thin v ∧ 0<u ∧ z=u+v+2*4^i := by
  induction m generalizing z with
  | zero => simp [markedWords] at hz
  | succ m ih =>
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨x,hx,d,hd,he⟩ := ordinary_mem.mp h
      obtain ⟨u,v,i,hu,hv,hu₀,hxv⟩ := ih hx
      obtain ⟨a,ha,b,hb,hab⟩ := splitSmall d hd
      exact ⟨4*u+a,4*v+b,i+1,Thin.digit hu a ha,Thin.digit hv b hb,by omega,
        by rw [pow_succ]; omega⟩
    · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
      change 4*x+3=z at he
      obtain ⟨u,v,hu,hv,hxv⟩ := plain_split m hx
      exact ⟨4*u+1,4*v+0,0,Thin.digit hu 1 (by decide),Thin.digit hv 0 (by decide),
        by omega,by rw [pow_zero]; omega⟩

/-- Two marks can be assigned to opposite nonzero, distinct thin summands. -/
theorem split_double_marks (m : ℕ) {z : ℕ} (hz : z ∈ markedWords m 2) :
    ∃ u v i j : ℕ, Thin u ∧ Thin v ∧ 0<u ∧ 0<v ∧ u≠v ∧ i≠j ∧
      z=u+v+2*4^i+2*4^j := by
  induction m generalizing z with
  | zero => simp [markedWords] at hz
  | succ m ih =>
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨x,hx,d,hd,he⟩ := ordinary_mem.mp h
      obtain ⟨u,v,i,j,hu,hv,hu₀,hv₀,huv,hij,hxv⟩ := ih hx
      obtain ⟨a,ha,b,hb,hab⟩ := splitSmall d hd
      exact ⟨4*u+a,4*v+b,i+1,j+1,Thin.digit hu a ha,Thin.digit hv b hb,by omega,
        by omega,by omega,by omega,by simp only [pow_succ]; omega⟩
    · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
      change 4*x+3=z at he
      obtain ⟨u,v,i,hu,hv,hu₀,hxv⟩ := split_one m hx
      exact ⟨4*u+0,4*v+1,i+1,0,Thin.digit hu 0 (by decide),Thin.digit hv 1 (by decide),
        by omega,by omega,by omega,by omega,by rw [pow_succ,pow_zero]; omega⟩


private theorem shifted_exclusive (u i : ℕ) (hu : Thin u) (hpos : 0<u) :
    2*u+4^i ∈ (pairSums V shifts \ U : Set ℕ) := by
  have hm : 2*u ∈ V := ⟨u,hu,rfl⟩
  refine ⟨⟨2*u,hm,4^i,⟨i,rfl⟩,rfl⟩,?_⟩
  intro h
  have hv₀ : 0 ∈ V := ⟨0,Thin.zero,rfl⟩
  have he : 0=2*u :=
    (direct h hv₀ (power_thin i) hm (show (2*u+4^i)+0=4^i+2*u by omega)).2
  omega

/-- At least three ordered pairs lie entirely outside U. The possible mixed
overlap costs at most two, so the row is strictly above the mixed formula. -/
theorem marked_row_exception (m : ℕ) {z : ℕ} (hz : z ∈ markedWords m 2) :
    2*(Nat.log 4 (2*z)+1) < sumRep S (2*z) := by
  obtain ⟨u,v,i,j,hu,hv,hu₀,hv₀,huv,hij,hs⟩ := split_double_marks m hz
  let a := 2*u+4^(i+1)
  let b := 2*v+4^(j+1)
  let c := 2*v+4^(i+1)
  let d := 2*u+4^(j+1)
  let exclusive := pairSums V shifts \ U
  have ha : a ∈ exclusive := shifted_exclusive u (i+1) hu hu₀
  have hb : b ∈ exclusive := shifted_exclusive v (j+1) hv hv₀
  have hc : c ∈ exclusive := shifted_exclusive v (i+1) hv hv₀
  have hd : d ∈ exclusive := shifted_exclusive u (j+1) hu hu₀
  have he : (4:ℕ)^(i+1) ≠ 4^(j+1) := by
    intro hp
    have := congrArg (Nat.log 4) hp
    simp only [Nat.log_pow (by decide : 1 < 4)] at this
    omega
  have hab : a≠b := by
    intro h
    have hpair := direct_shifts (show 2*u∈V from ⟨u,hu,rfl⟩)
      (show 4^(i+1)∈shifts from ⟨i+1,rfl⟩) (show 2*v∈V from ⟨v,hv,rfl⟩)
      (show 4^(j+1)∈shifts from ⟨j+1,rfl⟩) h
    exact he hpair.2
  have hac : a≠c := by dsimp [a,c]; omega
  have hbc : b≠c := by dsimp [b,c]; omega
  have habs : a+b=2*z := by dsimp [a,b]; simp only [pow_succ]; omega
  have hcds : c+d=2*z := by dsimp [c,d]; simp only [pow_succ]; omega
  have hextra : 3 ≤ sumRep exclusive (2*z) := by
    rw [sumRep_def]
    let pairs : Finset (ℕ × ℕ) := {(a,b),(b,a),(c,d)}
    have hcard : pairs.card=3 := by
      simp [pairs,hab,hac,hbc]
    rw [← hcard]
    apply Finset.card_le_card
    intro q hq
    simp only [pairs,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr habs,ha,hb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr
        (show b+a=2*z by omega),hb,ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hcds,hc,hd⟩
  have hn : 0<2*z := by omega
  have hsum := sumRep_union_identity U (pairSums V shifts) (2*z)
  rw [intersection_eq_shifts,mixed_count hn] at hsum
  have hsmall := shifts_row_le_two (2*z)
  change 3 ≤ sumRep (pairSums V shifts \ U) (2*z) at hextra
  change 2*(Nat.log 4 (2*z)+1) < sumRep (U ∪ pairSums V shifts) (2*z)
  omega

/-- The lower bound matches the existing quadratic-times-ternary-power upper
bound in order. At exponent m+3 this is 2*choose(m+2,2)*3^m. -/
theorem exceptional_count_lower (m : ℕ) :
    (m+1)*(m+2)*3^m ≤ exceptionalCount (4^(m+3)) := by
  have hinj : Function.Injective (fun z : ℕ => 2*z) := by
    intro a b h
    change 2*a=2*b at h
    omega
  rw [← card_double_marks, ← Finset.card_image_of_injective (markedWords (m+2) 2) hinj]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
  have hlt := marked_bound (m+2) 2 hz
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ?_,(marked_row_exception (m+2) hz).ne'⟩
  change 2*z < (4:ℕ)^((m+2)+1)
  rw [pow_succ]
  omega

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.card_double_marks
#print axioms Erdos66Certificates.BaseFour.split_double_marks

#print axioms Erdos66Certificates.BaseFour.marked_row_exception
#print axioms Erdos66Certificates.BaseFour.exceptional_count_lower
