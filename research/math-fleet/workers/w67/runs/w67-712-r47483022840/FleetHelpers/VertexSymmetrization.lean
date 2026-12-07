import FleetHelpers.VertexClone
import Mathlib

namespace FleetHelpers.VertexSymmetrization

variable {V : Type*} [DecidableEq V]

def star (F : Finset (Finset V)) (a : V) := F.filter (a ∈ ·)
def away (F : Finset (Finset V)) (a : V) := F.filter (a ∉ ·)
def copy (a b : V) (t : Finset V) := insert a (t.erase b)
def merge (F : Finset (Finset V)) (a b : V) :=
  away F a ∪ (star F b).image (copy a b)
def project (a b x : V) : V := if x = a then b else x

theorem away_project {a b : V} {t : Finset V} (h : a ∉ t) :
    t.image (project a b) = t := by
  calc
    _ = t.image id := Finset.image_congr (fun x hx => by
      have nx : x ≠ a := fun e => h (e ▸ hx)
      simp [project,nx])
    _ = t := by simp

theorem copy_project {a b : V} {t : Finset V} (ha : a ∉ t) (hb : b ∈ t) :
    (copy a b t).image (project a b) = t := by
  have h : a ∉ t.erase b := fun m => ha (Finset.mem_of_mem_erase m)
  rw [copy,Finset.image_insert,away_project h]
  simpa [project] using Finset.insert_erase hb

theorem no_b_copy {a b : V} (ab : a ≠ b) (t : Finset V) : b ∉ copy a b t := by
  simp [copy,ab.symm]

theorem projection {a b : V} {F : Finset (Finset V)} {t : Finset V}
    (u : ∀ e ∈ F, ¬(a ∈ e ∧ b ∈ e)) (h : t ∈ merge F a b) :
    t.image (project a b) ∈ F := by
  rcases Finset.mem_union.mp h with old | new
  · obtain ⟨hf,ha⟩ := Finset.mem_filter.mp old
    simpa [away_project ha] using hf
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp new
    obtain ⟨hf,hb⟩ := Finset.mem_filter.mp he
    have ha : a ∉ e := fun ha => u e hf ⟨ha,hb⟩
    simpa [copy_project ha hb] using hf

theorem tetraFree {F : Finset (Finset V)} {a b : V}
    (old : VertexClone.tetraFree F) (u : ∀ e ∈ F, ¬(a ∈ e ∧ b ∈ e)) :
    VertexClone.tetraFree (merge F a b) := by
  intro i j k l four
  apply old (project a b i) (project a b j) (project a b k) (project a b l)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := four
  exact ⟨by simpa using projection u h₁,by simpa using projection u h₂,
    by simpa using projection u h₃,by simpa using projection u h₄⟩

theorem uncovered {F : Finset (Finset V)} {a b : V} (ab : a ≠ b) :
    ∀ t ∈ merge F a b, ¬(a ∈ t ∧ b ∈ t) := by
  intro t ht h
  rcases Finset.mem_union.mp ht with x | y
  · exact (Finset.mem_filter.mp x).2 h.1
  · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp y
    exact no_b_copy ab e h.2

theorem merge_card {F : Finset (Finset V)} {a b : V}
    (u : ∀ e ∈ F, ¬(a ∈ e ∧ b ∈ e)) :
    (merge F a b).card = (away F a).card + (star F b).card := by
  have h : Disjoint (away F a) ((star F b).image (copy a b)) := by
    apply Finset.disjoint_left.mpr
    intro t old new
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp new
    exact (Finset.mem_filter.mp old).2 (Finset.mem_insert_self _ _)
  rw [merge,Finset.card_union_of_disjoint h]
  congr 1
  apply Finset.card_image_of_injOn
  intro e he f hf same
  have e' := Finset.mem_filter.mp he
  have f' := Finset.mem_filter.mp hf
  have ea : a ∉ e := fun x => u _ e'.1 ⟨x,e'.2⟩
  have fa : a ∉ f := fun x => u _ f'.1 ⟨x,f'.2⟩
  simpa only [copy_project ea e'.2,copy_project fa f'.2] using congrArg (Finset.image (project a b)) same

theorem monotone_card {F : Finset (Finset V)} {a b : V}
    (u : ∀ e ∈ F, ¬(a ∈ e ∧ b ∈ e)) (smaller : (star F a).card ≤ (star F b).card) :
    F.card ≤ (merge F a b).card := by
  have partition : F = away F a ∪ star F a := by
    ext t
    by_cases h : a ∈ t <;> simp [away,star,h]
  have dis : Disjoint (away F a) (star F a) := by
    apply Finset.disjoint_left.mpr
    intro t hn hy
    exact (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hy).2
  have size := congrArg Finset.card partition
  rw [Finset.card_union_of_disjoint dis] at size
  rw [merge_card u]
  omega

theorem equal_links {F : Finset (Finset V)} {a b x y : V}
    (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
    (u : ∀ e ∈ F, ¬(a ∈ e ∧ b ∈ e)) :
    ({a,x,y} : Finset V) ∈ merge F a b ↔ ({b,x,y} : Finset V) ∈ merge F a b := by
  constructor
  · intro h
    have hb : ({b,x,y} : Finset V) ∈ F := by
      simpa [project,xa,ya] using projection u h
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    exact ⟨hb,by simp [ab,xa.symm,ya.symm]⟩
  · intro h
    rcases Finset.mem_union.mp h with old | new
    · apply Finset.mem_union_right
      have hb : ({b,x,y} : Finset V) ∈ star F b :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp old).1, by simp⟩
      apply Finset.mem_image.mpr
      exact ⟨_,hb,by ext z; simp [copy]; aesop⟩
    · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp new
      have bad := no_b_copy ab t
      rw [ht] at bad
      simp at bad

theorem uniform {F : Finset (Finset V)} {a b : V}
    (u : ∀ e ∈ F, ¬(a ∈ e ∧ b ∈ e)) (h : ∀ e ∈ F, e.card = 3) :
    ∀ t ∈ merge F a b, t.card = 3 := by
  intro t ht
  rcases Finset.mem_union.mp ht with old | new
  · exact h t (Finset.mem_filter.mp old).1
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp new
    obtain ⟨hf,hb⟩ := Finset.mem_filter.mp he
    have ha : a ∉ e.erase b := fun m => u e hf ⟨Finset.mem_of_mem_erase m,hb⟩
    rw [copy,Finset.card_insert_of_notMem ha,Finset.card_erase_of_mem hb,h e hf]

end FleetHelpers.VertexSymmetrization
