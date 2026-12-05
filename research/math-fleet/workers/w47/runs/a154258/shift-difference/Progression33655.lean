module
public import GapRectangle98
public import Init.Data.List.Sort.Lemmas
public import Init.Omega

@[expose] public section
namespace A154258.Progression33655

abbrev step : Nat := 33655
abbrev lower : Nat := 5195255040

private def earlier (x y : Nat) : Prop :=
  x%step<y%step ∨ (x%step=y%step ∧ (x=y ∨ x+lower≤y))

private instance (x y : Nat) : Decidable (earlier x y) := by unfold earlier; infer_instance

private theorem earlier_trans {a b c : Nat} (h : earlier a b) (j : earlier b c) : earlier a c := by
  unfold earlier at *
  omega

private def consecutive (x : Nat) : List Nat → Bool
  | [] => true
  | y::ys => decide (earlier x y) && consecutive y ys

private def check : List Nat → Bool
  | [] => true
  | x::xs => consecutive x xs

private theorem from_chain (xs : List Nat) (a : Nat) (h : consecutive a xs=true) :
    (∀ v∈xs, earlier a v) ∧ xs.Pairwise earlier := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    have z := Bool.and_eq_true_iff.mp h
    have ab : earlier a b := of_decide_eq_true z.1
    obtain ⟨bsub,rest⟩ := ih b z.2
    refine ⟨?_,List.pairwise_cons.mpr ⟨bsub,rest⟩⟩
    intro v membership
    rcases List.mem_cons.mp membership with vEq|tail
    · exact vEq ▸ ab
    · exact earlier_trans ab (bsub v tail)

private theorem check_sound (xs : List Nat) (h : check xs=true) : xs.Pairwise earlier := by
  cases xs with
  | nil => exact .nil
  | cons a as => exact List.pairwise_cons.mpr (from_chain as a h)

private theorem compare_mem {x y : Nat} (l : List Nat) (h : l.Pairwise earlier)
    (hx : x∈l) (hy : y∈l) : x=y ∨ earlier x y ∨ earlier y x := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    have z := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with hxa|hx'
    · subst x
      rcases List.mem_cons.mp hy with hya|hy'
      · exact Or.inl hya.symm
      · exact Or.inr (Or.inl (z.1 y hy'))
    · rcases List.mem_cons.mp hy with hya|hy'
      · subst y
        exact Or.inr (Or.inr (z.1 x hx'))
      · exact ih z.2 hx' hy'

private def accept (s t : Nat) : Bool :=
  decide (2≤s ∧ 2≤t ∧ ((GapRectangle98.pair s).1%2=1 ∨ (GapRectangle98.pair t).1%2=1))

private def values : List Nat :=
  (List.range 105).flatMap fun s =>
    (List.range 53).filterMap fun t =>
      if accept s t then some (GapRectangle98.value s t) else none

private def sorted : List Nat :=
  values.mergeSort fun x y => decide (x%step<y%step ∨ (x%step=y%step ∧ x≤y))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem verified : check sorted=true := by decide

private theorem mem_sorted (s t : Nat) (hs : s≤104) (ht : t≤52) (ha : GapRectangle98.eligible s t) :
    GapRectangle98.value s t∈sorted := by
  apply List.mem_mergeSort.mpr
  have h : accept s t=true := decide_eq_true ha
  apply List.mem_flatMap.mpr
  refine ⟨s,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_filterMap.mpr ⟨t,List.mem_range.mpr (by omega),by simp [h]⟩

theorem minimum_in_rectangle {s t b u : Nat} (hs : s≤104) (ht : t≤52) (hb : b≤104) (hu : u≤52)
    (ha : GapRectangle98.eligible s t) (hc : GapRectangle98.eligible b u)
    (mod : GapRectangle98.value s t%step=GapRectangle98.value b u%step)
    (lt : GapRectangle98.value s t<GapRectangle98.value b u) :
    GapRectangle98.value s t+lower≤GapRectangle98.value b u := by
  have q := compare_mem sorted (check_sound sorted verified) (mem_sorted s t hs ht ha) (mem_sorted b u hb hu hc)
  unfold earlier at q
  omega

#print axioms minimum_in_rectangle
end A154258.Progression33655
