import CanonicalBridge
import SharpWitness90

/-! Finite certificates showing how many of the 40 old points must be
removed before a given collection of new points can be inserted. All site
numbers in this module are the canonical one-based interval coordinates. -/

namespace Erdos142Interval90.Stability
open FourAP90

def original : Finset ℕ := points.toFinset

theorem original_card : original.card = 40 :=
  (List.toFinset_card_of_nodup points_nodup).trans points_length

/-- An original four-term row is encoded by 32 times its start plus its step. -/
def row (c : ℕ) : Finset ℕ :=
  let a := c / 32
  let d := c % 32
  {a, a+d, a+2*d, a+3*d}

def core (outside : Finset ℕ) (c : ℕ) : Finset ℕ := row c \ outside

def Usable (outside ignored : Finset ℕ) (c : ℕ) (board : Finset ℕ := original) : Prop :=
  0 < c % 32 ∧ core outside c ⊆ board ∧ Disjoint (core outside c) ignored

instance (outside ignored : Finset ℕ) (c : ℕ) (board : Finset ℕ) : Decidable (Usable outside ignored c board) := by
  unfold Usable
  infer_instance

/-- Each usable row forces a fresh omission from the original example. -/
private theorem missing {board T outside ignored : Finset ℕ} (free : (T : Set ℕ).IsAPOfLengthFree 4)
    (present : outside ⊆ T) {c : ℕ} (ok : Usable outside ignored c board) :
    ∃ x ∈ core outside c, x ∈ (board \ T) \ ignored := by
  obtain ⟨hd,within,fresh⟩ := ok
  have miss : ∃ x ∈ row c, x ∉ T := by
    by_contra! included
    apply no_terms (S := T) (k := 4) (a := c / 32) (d := c % 32) free (by decide) hd
    intro j hj
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · exact included _ (by simp [row])
    · exact included _ (by simp [row])
    · exact included _ (by simp [row])
    · exact included _ (by simp [row])
  obtain ⟨x,hrow,hout⟩ := miss
  have member : x ∈ core outside c := Finset.mem_sdiff.mpr ⟨hrow,fun h => hout (present h)⟩
  exact ⟨x,member,Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨within member,hout⟩,fun h => (Finset.disjoint_left.mp fresh) member h⟩⟩

private theorem count_disjoint (parts : List (Finset ℕ)) (pool : Finset ℕ)
    (separate : parts.Pairwise Disjoint) (hit : ∀ s ∈ parts, ∃ x ∈ s, x ∈ pool) :
    parts.length ≤ pool.card := by
  induction parts generalizing pool with
  | nil => simp
  | cons s rest ih =>
    obtain ⟨x,hxs,hxp⟩ := hit s (by simp)
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp separate
    have bound := ih (pool.erase x) tail (by
      intro r hr
      obtain ⟨y,hyr,hyp⟩ := hit r (by simp [hr])
      have ne : y ≠ x := fun e => (Finset.disjoint_left.mp (first r hr)) hxs (e ▸ hyr)
      exact ⟨y,hyr,Finset.mem_erase.mpr ⟨ne,hyp⟩⟩)
    have size := Finset.card_erase_of_mem hxp
    have pos := Finset.card_pos.mpr ⟨x,hxp⟩
    simp only [List.length_cons]
    omega

def Impossible (limit : ℕ) (outside ignored : Finset ℕ) (board : Finset ℕ := original) : Prop :=
  ∀ T : Finset ℕ, (T : Set ℕ).IsAPOfLengthFree 4 → outside ⊆ T →
    ((board \ T) \ ignored).card ≤ limit → False

theorem empty_row {k : ℕ} {o e board : Finset ℕ} {c : ℕ}
    (h : Usable o e c board ∧ core o c = ∅) : Impossible k o e board := by
  intro T free present _
  obtain ⟨x,hx,-⟩ := missing free present h.1
  rw [h.2] at hx
  exact Finset.notMem_empty _ hx

theorem matching {k : ℕ} {o e board : Finset ℕ} {rows : List ℕ}
    (h : k < rows.length ∧ (rows.all (fun c => decide (Usable o e c board)) = true) ∧ ((rows.map (core o)).Pairwise Disjoint)) :
    Impossible k o e board := by
  intro T free present limit
  have enough := count_disjoint (rows.map (core o)) ((board \ T) \ e) h.2.2 (by
    intro s hs
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
    exact missing free present (of_decide_eq_true (List.all_eq_true.mp h.2.1 c hc)))
  simp only [List.length_map] at enough
  omega

theorem branch {k : ℕ} {o e board : Finset ℕ} {c : ℕ} (ok : Usable o e c board)
    (next : ∀ x ∈ core o c, Impossible (k-1) o (insert x e) board) : Impossible k o e board := by
  intro T free present limit
  obtain ⟨x,hcore,hx⟩ := missing free present ok
  apply next x hcore T free present
  have same : (board \ T) \ insert x e = ((board \ T) \ e).erase x := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
    tauto
  rw [same,Finset.card_erase_of_mem hx]
  omega

/-- One, two or three eligible omissions exhaust the next branch. -/
theorem one {k : ℕ} {o e board : Finset ℕ} {c x : ℕ} (g : Usable o e c board ∧ core o c ⊆ {x})
    (hx : Impossible (k-1) o (insert x e) board) : Impossible k o e board := by
  apply branch g.1
  intro t ht
  obtain rfl : t = x := Finset.mem_singleton.mp (g.2 ht)
  exact hx

theorem two {k : ℕ} {o e board : Finset ℕ} {c x y : ℕ} (g : Usable o e c board ∧ core o c ⊆ {x,y})
    (hx : Impossible (k-1) o (insert x e) board) (hy : Impossible (k-1) o (insert y e) board) :
    Impossible k o e board := by
  apply branch g.1
  intro t ht
  have cases : t = x ∨ t = y := by simpa only [Finset.mem_insert,Finset.mem_singleton] using g.2 ht
  rcases cases with rfl | rfl
  · exact hx
  · exact hy

theorem three {k : ℕ} {o e board : Finset ℕ} {c x y z : ℕ} (g : Usable o e c board ∧ core o c ⊆ {x,y,z})
    (hx : Impossible (k-1) o (insert x e) board) (hy : Impossible (k-1) o (insert y e) board)
    (hz : Impossible (k-1) o (insert z e) board) : Impossible k o e board := by
  apply branch g.1
  intro t ht
  have cases : t = x ∨ t = y ∨ t = z := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using g.2 ht
  rcases cases with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz

/-- At a binary decision the omitted point consumes one unit of the
remaining deletion budget, while a retained point joins the positive sites. -/
theorem choose_board_site {k x : ℕ} {o e board : Finset ℕ} (site : x ∈ board ∧ x ∉ e)
    (omitted : Impossible (k-1) o (insert x e) board)
    (retained : Impossible k (insert x o) e board) : Impossible k o e board := by
  intro T free present limit
  by_cases chosen : x ∈ T
  · exact retained T free (Finset.insert_subset_iff.mpr ⟨chosen,present⟩) limit
  · have hx : x ∈ (board \ T) \ e :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨site.1,chosen⟩,site.2⟩
    apply omitted T free present
    have same : (board \ T) \ insert x e = ((board \ T) \ e).erase x := by
      ext y
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase,not_or]
      tauto
    rw [same,Finset.card_erase_of_mem hx]
    omega

end Erdos142Interval90.Stability
