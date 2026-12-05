import CyclicBranchParity

/-! The cyclic branch construction as a map on a finite Boolean cube. -/

noncomputable section

namespace MathFleet.W58.CubeBranchOutmap

open MathFleet.W58.FoldedTranscripts
open MathFleet.W58.WeightedFoldedWalk
open MathFleet.W58.EscapeTranscripts
open MathFleet.W58.CyclicBranchBits
open MathFleet.W58.CyclicBranchParity

abbrev Cube (n : ℕ) := Fin n → Bool

def Separates {n : ℕ} (F : Cube n → Cube n) : Prop :=
  ∀ x y, (∀ i, x i = y i ∨ F x i = F y i) → x = y

def Generic {n : ℕ} (w : Fin n → ℝ) : Prop := ¬ SignedSum (List.ofFn w) 0

def word {n : ℕ} (w : Fin n → ℝ) (x : Cube n) : List FoldedDrift.Letter :=
  List.ofFn fun i => ⟨w i, x i⟩

theorem word_weights {n : ℕ} (w : Fin n → ℝ) (x : Cube n) :
    (word w x).map FoldedDrift.Letter.weight = List.ofFn w :=
  (List.ofFn_comp' (fun i => (⟨w i, x i⟩ : FoldedDrift.Letter)) FoldedDrift.Letter.weight).symm

theorem word_inputs {n : ℕ} (w : Fin n → ℝ) (x : Cube n) :
    (word w x).map FoldedDrift.Letter.negative = List.ofFn x :=
  (List.ofFn_comp' (fun i => (⟨w i, x i⟩ : FoldedDrift.Letter)) FoldedDrift.Letter.negative).symm

private theorem transcript_length {n : ℕ} (w : Fin n → ℝ) (x : Cube n) :
    (transcript (word w x)).length = n := by
  have h := congrArg List.length (decode (word w x))
  simpa only [List.length_map, word, List.length_ofFn] using h

private def values {α : Type*} {n : ℕ} (l : List α) (h : l.length = n) (i : Fin n) : α :=
  l.get ⟨i.val, by rw [h]; exact i.isLt⟩

private theorem ofFn_values {α : Type*} {n : ℕ} (l : List α) (h : l.length = n) :
    List.ofFn (values l h) = l := by
  subst n
  exact List.ofFn_get l

def eventVector {n : ℕ} (w : Fin n → ℝ) (x : Cube n) : Fin n → Event :=
  values (transcript (word w x)) (transcript_length w x)

theorem vector_list {n : ℕ} (w : Fin n → ℝ) (x : Cube n) :
    List.ofFn (eventVector w x) = transcript (word w x) :=
  ofFn_values _ _

theorem decode_at {n : ℕ} (w : Fin n → ℝ) (x : Cube n) (i : Fin n) :
    underlying (eventVector w x i) = ⟨w i, x i⟩ := by
  have h : List.ofFn (fun j => underlying (eventVector w x j)) = word w x :=
    (List.ofFn_comp' (eventVector w x) underlying).trans
      ((congrArg (List.map underlying) (vector_list w x)).trans (decode _))
  exact congrFun (List.ofFn_injective h) i

def branchMap {n : ℕ} (w : Fin n → ℝ) (x : Cube n) (i : Fin n) : Bool :=
  (eventVector w x i).output

private theorem forall2_ofFn {α β : Type*} {n : ℕ} {R : α → β → Prop}
    {f : Fin n → α} {g : Fin n → β} (h : ∀ i, R (f i) (g i)) :
    List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp, ?_⟩
  intro j hj hk
  simp only [List.get_ofFn]
  exact h ⟨j, by simpa only [List.length_ofFn] using hj⟩

theorem branchMap_separates {n : ℕ} (w : Fin n → ℝ) (hn : Generic w) :
    Separates (branchMap w) := by
  intro x y h
  have pairs : ∀ i, Compatible (eventVector w x i) (eventVector w y i) := by
    intro i
    have hx := decode_at w x i
    have hy := decode_at w y i
    refine ⟨(congrArg FoldedDrift.Letter.weight hx).trans
      (congrArg FoldedDrift.Letter.weight hy).symm, ?_⟩
    rcases h i with hi | hi
    · exact Or.inl ((congrArg FoldedDrift.Letter.negative hx).trans
        (hi.trans (congrArg FoldedDrift.Letter.negative hy).symm))
    · exact Or.inr hi
  have hc := forall2_ofFn pairs
  rw [vector_list, vector_list] at hc
  have hw : ¬ SignedSum ((word w x).map FoldedDrift.Letter.weight) 0 := by
    rw [word_weights]
    exact hn
  have same := congrArg (List.map FoldedDrift.Letter.negative) (separated _ _ hw hc)
  exact List.ofFn_injective (by simpa only [word_inputs] using same)

def boolParity : List Bool → Bool
  | [] => false
  | b :: bs => toggle (boolParity bs) b

def cubeParity {n : ℕ} (x : Cube n) : Bool := boolParity (List.ofFn x)

private theorem parity_outputs (es : List Event) :
    boolParity (es.map Event.output) = parity es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (fun b => toggle b e.output) ih

theorem map_outputs {n : ℕ} (w : Fin n → ℝ) (x : Cube n) :
    List.ofFn (branchMap w x) = (transcript (word w x)).map Event.output :=
  (List.ofFn_comp' (eventVector w x) Event.output).trans
    (congrArg (List.map Event.output) (vector_list w x))

def signedScore {n : ℕ} (w : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i, if x i then -w i else w i

private theorem drift_sum (as : List FoldedDrift.Letter) :
    FoldedDrift.drift as = (as.map FoldedDrift.increment).sum := by
  induction as with
  | nil => rfl
  | cons a as ih => exact congrArg (FoldedDrift.increment a + ·) ih

theorem word_drift {n : ℕ} (w : Fin n → ℝ) (x : Cube n) :
    FoldedDrift.drift (word w x) = signedScore w x := by
  rw [drift_sum]
  change (List.map FoldedDrift.increment
    (List.ofFn (fun i => (⟨w i, x i⟩ : FoldedDrift.Letter)))).sum = _
  rw [← List.ofFn_comp']
  exact Fin.sum_ofFn _

theorem branchMap_parity {n : ℕ} (w : Fin n → ℝ) (hn : Generic w) (x : Cube n) :
    cubeParity (branchMap w x) = (if signedScore w x < 0 then true else false) := by
  have hw : ¬ SignedSum ((word w x).map FoldedDrift.Letter.weight) 0 := by
    rw [word_weights]
    exact hn
  rw [cubeParity, map_outputs, parity_outputs, transcript_parity _ hw, word_drift]

theorem exists_separating_threshold_map {n : ℕ} (w : Fin n → ℝ) (hn : Generic w) :
    ∃ F : Cube n → Cube n, Separates F ∧
      ∀ x, cubeParity (F x) = (if signedScore w x < 0 then true else false) :=
  ⟨branchMap w, branchMap_separates w hn, branchMap_parity w hn⟩

theorem bijective_of_separates {n : ℕ} {F : Cube n → Cube n} (h : Separates F) :
    Function.Bijective F := by
  have hinj : Function.Injective F := by
    intro x y hxy
    exact h x y (fun i => Or.inr (congrFun hxy i))
  exact Finite.injective_iff_bijective.mp hinj

theorem inverse_separates {n : ℕ} (e : Cube n ≃ Cube n) (h : Separates e) :
    Separates e.symm := by
  intro x y hxy
  apply e.symm.injective
  apply h
  intro i
  rcases hxy i with hi | hi
  · right
    simpa only [Equiv.apply_symm_apply] using hi
  · exact Or.inl hi

#print axioms branchMap_separates
#print axioms branchMap_parity
#print axioms exists_separating_threshold_map
#print axioms bijective_of_separates
#print axioms inverse_separates

end MathFleet.W58.CubeBranchOutmap
