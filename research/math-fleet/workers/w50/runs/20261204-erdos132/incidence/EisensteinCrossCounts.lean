import EisensteinTrianglePairs

namespace Erdos132.EisensteinCrossCounts

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily
open Erdos132.EisensteinGradePartners Erdos132.EisensteinTrianglePairs

def tipPairs : List (Tip × Tip) :=
  [(.origin,.origin),(.origin,.unit),(.origin,.negativeOmega),
   (.unit,.origin),(.unit,.unit),(.unit,.negativeOmega),
   (.negativeOmega,.origin),(.negativeOmega,.unit),(.negativeOmega,.negativeOmega)]

def blockCount (w v : List Bool) (L : Int) :=
  (tipPairs.filter (fun p => decide (normSq (encode w p.1) (encode v p.2)=L))).length

private theorem mono {α : Type} (xs : List α) (P Q : α → Bool)
    (imp : ∀ x, P x=true → Q x=true) : (xs.filter P).length≤(xs.filter Q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : P a <;> cases hq : Q a <;> simp_all [List.filter] <;> omega

/-- At most two of the nine ordered tip pairs across two distinct
translated triangles can realize the chosen off-diagonal maximum. -/
theorem blockCount_le_two (w v : List Bool) (len : w.length=v.length) (wv : w≠v) (L : Int)
    (bound : ∀ s t, normSq (encode w s) (encode v t)=L → s≠t ∧ MaximalPair w v s t) :
    blockCount w v L≤2 := by
  let P := fun p : Tip×Tip => decide (normSq (encode w p.1) (encode v p.2)=L)
  rcases common_tip w v len wv with ⟨u,ht⟩ | ⟨u,ht⟩
  · let Q := fun p : Tip×Tip => decide (p.1=u ∧ p.2≠u)
    have h := mono tipPairs P Q (by
      intro p hp
      obtain ⟨st,top⟩ := bound p.1 p.2 (of_decide_eq_true hp)
      have eq := ht p.1 p.2 st top
      exact decide_eq_true ⟨eq,fun e => st (eq.trans e.symm)⟩)
    have card : (tipPairs.filter Q).length=2 := by cases u <;> decide
    exact Nat.le_trans h (by omega)
  · let Q := fun p : Tip×Tip => decide (p.2=u ∧ p.1≠u)
    have h := mono tipPairs P Q (by
      intro p hp
      obtain ⟨st,top⟩ := bound p.1 p.2 (of_decide_eq_true hp)
      have eq := ht p.1 p.2 st top
      exact decide_eq_true ⟨eq,fun e => st (e.trans eq.symm)⟩)
    have card : (tipPairs.filter Q).length=2 := by cases u <;> decide
    exact Nat.le_trans h (by omega)

def GradeMaximum (m k : Nat) (L : Int) : Prop :=
  ∀ a b : List Bool, a.length=m → b.length=m → ∀ s t : Tip,
    normSq (encode a s) (encode b t)≠0 → grade (normSq (encode a s) (encode b t))=k →
    normSq (encode a s) (encode b t)≤L

theorem word_block_bound (m k : Nat) (small : k<m) (L : Int) (nz : L≠0)
    (g : grade L=k) (maximum : GradeMaximum m k L) (w v : List Bool)
    (hw : w.length=m) (hv : v.length=m) :
    blockCount w v L≤if v=partner k w then 2 else 0 := by
  have offer (s t : Tip) (eq : normSq (encode w s) (encode v t)=L) :
      WordTop k w v s t := by
    intro a b ha hb i j ne gr
    rw [eq]
    exact maximum a b (ha.trans hw) (hb.trans hv) i j ne gr
  have dataAt (s t : Tip) (eq : normSq (encode w s) (encode v t)=L) :
      v=partner k w ∧ s≠t :=
    forced_partner k w v s t (hw.trans hv.symm) (by omega) (fun z => nz (eq.symm.trans z)) ((congrArg grade eq).trans g)
      (offer s t eq)
  by_cases same : v=partner k w
  · rw [if_pos same]
    have wv : w≠v := by
      intro e
      have f : partner k w=w := same.symm.trans e.symm
      have h := (partner_fixed_iff k w).mp f
      omega
    apply blockCount_le_two w v (hw.trans hv.symm) wv L
    intro s t eq
    exact ⟨(dataAt s t eq).2,pair_top_of_word_top k w v s t (hw.trans hv.symm) wv
      ((congrArg grade eq).trans g) (offer s t eq)⟩
  · rw [if_neg same]
    have impossible (p : Tip×Tip) : normSq (encode w p.1) (encode v p.2)≠L :=
      fun e => same (dataAt p.1 p.2 e).1
    simp [blockCount,impossible]

end Erdos132.EisensteinCrossCounts

#print axioms Erdos132.EisensteinCrossCounts.word_block_bound
