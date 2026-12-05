import EisensteinTipExtrema
import EisensteinGradePartners

namespace Erdos132.EisensteinTrianglePairs

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily
open Erdos132.EisensteinExtremalWords Erdos132.EisensteinTipExtrema Erdos132.EisensteinGradePartners

theorem step_stretch (k : Nat) (z : Site) : stretch k (step z)=step (stretch k z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => exact ih (step z)

theorem translate_bit (b : Bool) (p q : Site) :
    prepend b (plus p q)=plus (prepend b p) (step q) := by
  apply Prod.ext <;> dsimp [prepend,plus,step] <;> omega

theorem encode_translate (w : List Bool) (s : Tip) :
    encode w s=plus (encode w .origin) (stretch w.length (point s)) := by
  induction w with
  | nil => cases s <;> rfl
  | cons b w ih =>
    simp only [encode,List.length_cons,stretch,step_stretch,ih,translate_bit]

theorem stretch_minus (k : Nat) (p q : Site) :
    stretch k (minus p q)=minus (stretch k p) (stretch k q) := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih =>
    have eq : step (minus p q)=minus (step p) (step q) := by
      apply Prod.ext <;> dsimp [step,minus] <;> omega
    simp only [stretch,eq,ih]

def centerDifference (w v : List Bool) : Site := minus (encode w .origin) (encode v .origin)

theorem centerDifference_ne {w v : List Bool} (len : w.length=v.length) (wv : w≠v) :
    centerDifference w v≠(0,0) := by
  intro e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  have eq : encode w .origin=encode v .origin := by
    apply Prod.ext <;> dsimp [centerDifference,minus] at a b ⊢ <;> omega
  exact wv (encode_unique w v .origin .origin len eq).1

theorem wordpair_energy (w v : List Bool) (len : w.length=v.length) (s t : Tip) :
    normSq (encode w s) (encode v t)=
      energy (centerDifference w v) w.length (point s) (point t) := by
  have d : minus (encode w s) (encode v t) =
      vector (centerDifference w v) w.length (point s) (point t) := by
    unfold vector
    rw [stretch_minus]
    have a := encode_translate w s
    have b := encode_translate v t
    rw [← len] at b
    rw [a,b]
    apply Prod.ext <;> dsimp [centerDifference,plus,minus] <;> omega
  have inc : normSq (encode w s) (encode v t)=size (minus (encode w s) (encode v t)) := by
    dsimp [size,minus,normSq]
    grind
  exact inc.trans (congrArg size d)

def MaximalPair (w v : List Bool) (s t : Tip) : Prop :=
  ∀ i j, normSq (encode w i) (encode v j)≤normSq (encode w s) (encode v t)

/-- For unequal binary words all longest distinct-tip edges between their
triangles have a fixed tip at one of the two ends. -/
theorem common_tip (w v : List Bool) (len : w.length=v.length) (wv : w≠v) :
    (∃ s₀, ∀ s t : Tip, s≠t → MaximalPair w v s t → s=s₀) ∨
    (∃ t₀, ∀ s t : Tip, s≠t → MaximalPair w v s t → t=t₀) := by
  have transfer (s t : Tip) (h : MaximalPair w v s t) :
      ∀ a b, energy (centerDifference w v) w.length (point a) (point b) ≤
        energy (centerDifference w v) w.length (point s) (point t) := by
    intro a b
    simpa only [←wordpair_energy w v len] using h a b
  rcases common_extreme_tip (centerDifference_ne len wv) w.length with ⟨s₀,h⟩ | ⟨t₀,h⟩
  · exact Or.inl ⟨s₀,fun s t st hst => h s t st (transfer s t hst)⟩
  · exact Or.inr ⟨t₀,fun s t st hst => h s t st (transfer s t hst)⟩

theorem partner_fixed_iff (k : Nat) (w : List Bool) : partner k w=w ↔ w.length≤k := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => decide
    | cons b w => cases b <;> simp [partner]
  | succ k ih =>
    cases w with
    | nil => simp [partner]
    | cons b w => simp [partner,ih]

/-- All nine edges between any distinct two word blocks have the same
nonzero ternary grade, independent of the two terminal tips. -/
theorem cross_grade (w v : List Bool) (len : w.length=v.length) (wv : w≠v)
    (i j s t : Tip) : normSq (encode w i) (encode v j)≠0 ∧
      grade (normSq (encode w i) (encode v j))=grade (normSq (encode w s) (encode v t)) := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact False.elim (wv rfl)
    | cons c v => simp at len
  | cons b w ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      by_cases bc : b=c
      · subst c
        have dv : w≠v := fun e => wv (congrArg (List.cons b) e)
        obtain ⟨nz,g⟩ := ih v (by simpa using len) dv
        have ne : encode w s≠encode v t := fun e => dv (encode_unique w v s t (by simpa using len) e).1
        have pos := norm_positive _ _ ne
        obtain ⟨n1,g1⟩ := graded_same b (encode w i) (encode v j) nz
        have g2 := (graded_same b (encode w s) (encode v t) (by omega)).2
        exact ⟨n1,g1.trans ((congrArg (fun z : Nat => z+1) g).trans g2.symm)⟩
      · obtain ⟨nz,g⟩ := graded_opposite bc (encode w i) (encode v j)
        have g2 := (graded_opposite bc (encode w s) (encode v t)).2
        exact ⟨nz,g.trans g2.symm⟩

theorem pair_top_of_word_top (k : Nat) (w v : List Bool) (s t : Tip)
    (len : w.length=v.length) (wv : w≠v) (g : grade (normSq (encode w s) (encode v t))=k)
    (top : WordTop k w v s t) : MaximalPair w v s t := by
  intro i j
  obtain ⟨nz,eq⟩ := cross_grade w v len wv i j s t
  exact top w v rfl rfl i j nz (eq.trans g)

end Erdos132.EisensteinTrianglePairs

#print axioms Erdos132.EisensteinTrianglePairs.common_tip
#print axioms Erdos132.EisensteinTrianglePairs.pair_top_of_word_top
