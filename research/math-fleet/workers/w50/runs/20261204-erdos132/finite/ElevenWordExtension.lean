import ElevenAssignments

namespace Erdos132.ElevenTemplateBudget

def words : List (List Nat) := [word6,word19,word23,word24,word48,word62,word63,word77,word108,
  word116,word131,word133,word139,word145,word146,word147,word157,word189,word191]

theorem templates : words.map fromWord = models := by
  simp only [words, models, List.map_cons, List.map_nil, fromWord6,fromWord19,fromWord23,fromWord24,fromWord48,fromWord62,
    fromWord63,fromWord77,fromWord108,fromWord116,fromWord131,fromWord133,fromWord139,
    fromWord145,fromWord146,fromWord147,fromWord157,fromWord189,fromWord191]

theorem listed {w : List Nat} (hw : w ∈ words) : fromWord w ∈ models := by
  rw [← templates]
  exact List.mem_map.mpr ⟨w,hw,rfl⟩

private theorem receiving_eq (xs : Assignment) (k : Nat) :
    receiving xs k = (xs.map Prod.snd).count k := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.2 = k <;> simp [receiving, h] at ih ⊢ <;> omega

theorem assigned_eq (xs : Assignment) : assigned xs = histogram (xs.map Prod.snd) := by
  simp [assigned,histogram,receiving_eq]

theorem histogram_append (u v : List Nat) : histogram (u++v) = add (histogram u) (histogram v) := by
  simp [histogram,add,List.count_append]

def withStar (w incoming : List Nat) : Assignment := (fromWord w).rows.zip incoming

def positiveRareCount (p : Counts) : Nat := ((values p).filter fun n => decide (0 < n ∧ n ≤ 11)).length

theorem rare_counts_positive (m : Model) (hm : m ∈ models) (p : Counts) :
    positiveRareCount (add m.base p) = rareCount (add m.base p) := by
  have ok : models.all (fun t => (values t.base).all (fun n => decide (0<n))) = true := by decide
  have pos := List.all_eq_true.mp ok m hm
  simp [values] at pos
  rcases pos with ⟨ha,hb,hc,hd,he⟩
  unfold positiveRareCount rareCount
  apply congrArg List.length
  apply List.filter_congr
  intro n hn
  simp [values,add] at hn
  have hp : 0 < n := by rcases hn with h | h | h | h | h <;> omega
  simp [hp]

/-- The first 45 entries describe the old ten vertices in the standard edge
order. The next ten entries give all edges to vertex eleven. Every original
label is realized and the conclusion counts only realized colours. -/
theorem two_rare_of_word (w incoming : List Nat) (hw : w ∈ words) (ten : incoming.length = 10)
    (valid : ∀ k ∈ incoming, k ∈ colors)
    (cards : ∀ p ∈ withStar w incoming, ∃ card ∈ models,
      extremes (deleted (histogram (w++incoming)) p.1 p.2) = extremes card.base) :
    2 ≤ positiveRareCount (histogram (w++incoming)) := by
  let m := fromWord w
  let xs := withStar w incoming
  have hm : m ∈ models := listed hw
  have nr : m.rows.length = 10 := by simp [m,fromWord]
  have fst : xs.map Prod.fst = m.rows := List.map_fst_zip (l₁ := m.rows) (l₂ := incoming) (by omega)
  have snd : xs.map Prod.snd = incoming := List.map_snd_zip (l₁ := m.rows) (l₂ := incoming) (by omega)
  have len : xs.length = 10 := by simpa using (congrArg List.length snd).trans ten
  have full : histogram (w++incoming) = add m.base (assigned xs) := by
    rw [histogram_append,assigned_eq,snd]; rfl
  rw [full,rare_counts_positive m hm]
  apply two_rare_of_cards m hm xs len fst.symm
  · intro p hp
    exact valid p.2 (snd ▸ List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro p hp
    rw [← full]
    exact cards p hp

end Erdos132.ElevenTemplateBudget
#print axioms Erdos132.ElevenTemplateBudget.templates
#print axioms Erdos132.ElevenTemplateBudget.assigned_eq
#print axioms Erdos132.ElevenTemplateBudget.rare_counts_positive
#print axioms Erdos132.ElevenTemplateBudget.two_rare_of_word
