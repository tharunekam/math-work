module
public import A350417EventTrace
public import Mathlib.Data.Finset.Max
@[expose] public section

namespace A350417.Event

/-- Enumerate the distinct positive sides at most k with total width F. -/
def fillWays : Nat → Nat → List (Finset Nat)
  | 0, F => if F = 0 then [∅] else []
  | k+1, F => fillWays k F ++
      if k+1 ≤ F then (fillWays k (F-(k+1))).map (insert (k+1)) else []

theorem mem_fillWays {k F : Nat} {S : Finset Nat}
    (hs : ∀ s ∈ S, 0 < s ∧ s ≤ k) (ht : (∑ s ∈ S, s) = F) : S ∈ fillWays k F := by
  induction k generalizing F S with
  | zero =>
    have empty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s h
      have := hs s h
      omega
    subst S
    simp at ht
    subst F
    simp [fillWays]
  | succ k ih =>
    by_cases hm : k+1 ∈ S
    · have heq := Finset.sum_erase_add S (fun x => x) hm
      have hk : k+1 ≤ F := by omega
      have hsum : (∑ s ∈ S.erase (k+1), s) = F-(k+1) := by omega
      have bound (s : Nat) (h : s ∈ S.erase (k+1)) : 0 < s ∧ s ≤ k := by
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
        have H := hs s hmem
        omega
      rw [fillWays, if_pos hk]
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨S.erase (k+1), ih bound hsum, Finset.insert_erase hm⟩
    · apply List.mem_append_left
      apply ih _ ht
      intro s h
      have H := hs s h
      exact ⟨H.1, by
        by_contra! high
        have : s = k+1 := by omega
        exact hm (this ▸ h)⟩

/-- Earliest remaining release below H, with H as the sentinel. -/
def firstRelease (H t : Nat) (cal : Nat → Nat) : Nat :=
  let ends := (Finset.range H).filter (fun j => t<j ∧ 0<cal j)
  if h : ends.Nonempty then ends.min' h else H

theorem firstRelease_terminal {t H : Nat} {cal : Nat → Nat}
    (zero : ∀ j, t<j → j<H → cal j=0) : firstRelease H t cal=H := by
  unfold firstRelease
  dsimp only
  split
  next h =>
    obtain ⟨j,hj⟩ := h
    obtain ⟨hjH,hjt,pos⟩ := Finset.mem_filter.mp hj
    have : cal j=0 := zero j hjt (Finset.mem_range.mp hjH)
    omega
  next => rfl

theorem firstRelease_step {t u H : Nat} {cal : Nat → Nat}
    (hlo : t<u) (hhi : u<H) (pos : 0<cal u)
    (early : ∀ j, t<j → j<u → cal j=0) : firstRelease H t cal=u := by
  let ends := (Finset.range H).filter (fun j => t<j ∧ 0<cal j)
  have mem : u ∈ ends := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi,hlo,pos⟩
  have ne : ends.Nonempty := ⟨u,mem⟩
  change (if h : ends.Nonempty then ends.min' h else H) = u
  rw [dif_pos ne]
  apply le_antisymm (Finset.min'_le _ _ mem)
  by_contra! small
  obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp (Finset.min'_mem ends ne)
  have := early (ends.min' ne) h1 small
  omega

/-- Every batch at a search node must pass its continuation. Running out of
fuel returns false. The history is reversed to make extending it constant-time. -/
def verifyRuns (k H : Nat) (allowed : List Batch → Bool) :
    Nat → Nat → Nat → Finset Nat → (Nat → Nat) → List Batch → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1,t,F,A,cal,rev =>
    (fillWays k F).all fun S =>
      if S.Nonempty ∧ S⊆A then
        let updated := addRelease cal t S
        let u := firstRelease H t updated
        let history := (⟨t,S⟩ : Batch)::rev
        if u<H then verifyRuns k H allowed fuel u (updated u) (A\S) updated history
        else allowed history.reverse
      else true

theorem verifyRuns_sound {k H : Nat} {allowed : List Batch → Bool} :
    ∀ {fuel t F A cal rev tr}, (∀ s∈A, 0<s ∧ s≤k) →
      verifyRuns k H allowed fuel t F A cal rev = true →
      EventRun H t F A cal tr → allowed (rev.reverse ++ tr) = true := by
  intro fuel
  induction fuel with
  | zero => simp [verifyRuns]
  | succ fuel ih =>
    intro t F A cal rev tr hav checked run
    simp only [verifyRuns, List.all_eq_true] at checked
    cases run with
    | terminal ht nonempty sub sum current =>
      have cm := mem_fillWays (fun s hs => hav s (sub hs)) sum
      have q := checked _ cm
      rw [if_pos ⟨nonempty,sub⟩] at q
      simp only [firstRelease_terminal current, lt_self_iff_false, ↓reduceIte, List.reverse_cons] at q
      exact q
    | step ht nonempty sub sum hlo hhi pos early rest =>
      have cm := mem_fillWays (fun s hs => hav s (sub hs)) sum
      have q := checked _ cm
      rw [if_pos ⟨nonempty,sub⟩] at q
      simp only [firstRelease_step hlo hhi pos early, if_pos hhi] at q
      have hnext := ih (fun s hs => hav s (Finset.mem_sdiff.mp hs).1) q rest
      simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using hnext

#print axioms verifyRuns_sound
end A350417.Event
