import QuadProfile
import Mathlib

namespace Erdos132.QuadraticPalette

def Frame.hit_symm (f : Frame) (p q : Profile) : f.hit p q = f.hit q p := by
  have he : f.pair p q = f.pair q p := by
    unfold Frame.pair Frame.form
    split <;> ring
  simp only [Frame.hit, he]

variable {α : Type*}

def added (hit : α → α → Bool) (chosen : List α) : List α → ℕ
  | [] => 0
  | v::vs => (chosen.filter (hit v)).length + added hit (v::chosen) vs

theorem search_sound (adj hit : α → α → Bool) (fuel : ℕ)
    (chosen pool requested : List α) (edges : ℕ)
    (ok : search adj hit fuel chosen pool edges=true) (sub : requested.Sublist pool)
    (cl : requested.Pairwise (fun p q => adj p q=true)) :
    edges+added hit chosen requested ≤ chosen.length+requested.length := by
  induction fuel generalizing chosen pool requested edges with
  | zero =>
    simp only [search, Bool.and_eq_true, decide_eq_true_eq] at ok
    have empty : pool=[] := List.isEmpty_iff.mp ok.2
    subst pool
    have wh := List.eq_nil_of_sublist_nil sub
    subst requested
    simpa [added] using ok.1
  | succ fuel ih =>
    cases pool with
    | nil =>
      have wh := List.eq_nil_of_sublist_nil sub
      subst requested
      simpa [search,added] using ok
    | cons v vs =>
      simp only [search,Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases List.sublist_cons_iff.mp sub with skip|⟨rest,rfl,hrest⟩
      · exact ih chosen vs requested edges ok.2.1 skip cl
      · obtain ⟨all,tail⟩ := List.pairwise_cons.mp cl
        have fs := hrest.filter (adj v)
        rw [List.filter_eq_self.mpr all] at fs
        have step := ih (v::chosen) _ rest _ ok.2.2 fs tail
        simp only [List.length_cons,added] at step ⊢
        omega

open Finset

variable [DecidableEq α]

def ordered (hit : α → α → Bool) (C : Finset α) : ℕ :=
  (C.offDiag.filter (fun e => hit e.1 e.2=true)).card

private theorem add_vertex (hit : α → α → Bool) (sym : ∀ p q, hit p q=hit q p) (p : α) (chosen : List α) :
    ordered hit (p::chosen).toFinset ≤ ordered hit chosen.toFinset +
      2*(chosen.filter (hit p)).length := by
  classical
  let C := chosen.toFinset
  let H := (chosen.filter (hit p)).toFinset
  let ok (e : α×α) := hit e.1 e.2=true
  have first : ((({p}:Finset α) ×ˢ C).filter ok) ⊆ ({p}:Finset α) ×ˢ H := by
    rintro ⟨a,b⟩ hp
    obtain ⟨h,eq⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain rfl : a=p := mem_singleton.mp ha
    exact mem_product.mpr ⟨mem_singleton_self _, List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_toFinset.mp hb,eq⟩)⟩
  have last : ((C ×ˢ ({p}:Finset α)).filter ok) ⊆ H ×ˢ ({p}:Finset α) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨h,eq⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain rfl : b=p := mem_singleton.mp hb
    exact mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp ha,(sym p a).trans eq⟩),mem_singleton_self _⟩
  have hcap : H.card≤(chosen.filter (hit p)).length := List.toFinset_card_le _
  have fcap : ((({p}:Finset α) ×ˢ C).filter ok).card ≤ H.card := by
    simpa using card_le_card first
  have lcap : ((C ×ˢ ({p}:Finset α)).filter ok).card ≤ H.card := by
    simpa using card_le_card last
  change ordered hit (insert p C) ≤ ordered hit C+_
  by_cases mem : p∈C
  · rw [insert_eq_of_mem mem]
    omega
  · unfold ordered
    change (((insert p C).offDiag).filter ok).card ≤ (C.offDiag.filter ok).card+_
    rw [offDiag_insert mem,filter_union,filter_union]
    have u₁ := card_union_le (C.offDiag.filter ok) ((({p}:Finset α) ×ˢ C).filter ok)
    have u₂ := card_union_le ((C.offDiag.filter ok) ∪ ((({p}:Finset α) ×ˢ C).filter ok))
      ((C ×ˢ ({p}:Finset α)).filter ok)
    omega

theorem ordered_extensions (hit : α → α → Bool) (sym : ∀ p q, hit p q=hit q p) (chosen wanted : List α) :
    ordered hit (wanted.reverse++chosen).toFinset ≤
      ordered hit chosen.toFinset+2*added hit chosen wanted := by
  induction wanted generalizing chosen with
  | nil => simp [added]
  | cons p ps ih =>
    have step := add_vertex hit sym p chosen
    have rec := ih (p::chosen)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,added]
    omega

theorem checked_subset (f : Frame) (nonzero : f.den≠0) (ok : f.check=true)
    (C : Finset Profile) (mem : ∀ p∈C, p∈f.pool)
    (cl : ∀ p∈C, ∀ q∈C, p≠q → f.adj p q=true) :
    ordered f.hit C ≤ 2*C.card := by
  classical
  let wanted := (f.pool.filter (fun p => decide (p∈C))).dedup
  have sub : wanted.Sublist f.pool := (List.dedup_sublist _).trans (List.filter_sublist ..)
  have hm (p : Profile) : p∈wanted ↔ p∈C := by
    change p∈(f.pool.filter _).dedup ↔ _
    simp only [List.mem_dedup,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨mem p h,h⟩⟩
  have clique : wanted.Pairwise (fun p q => f.adj p q=true) := by
    refine (List.nodup_dedup _).imp_of_mem ?_
    intro p q hp hq ne
    exact cl p ((hm p).mp hp) q ((hm q).mp hq) ne
  have h := search_sound f.adj f.hit f.pool.length [] f.pool wanted 0
    (by simpa [Frame.check,nonzero] using ok) sub clique
  have cmp := ordered_extensions f.hit f.hit_symm [] wanted
  have eq : wanted.reverse.toFinset=C := by
    ext p
    simp only [List.mem_toFinset,List.mem_reverse,hm]
  have sz : wanted.length=C.card := by
    rw [←eq,List.toFinset_card_of_nodup (List.nodup_reverse.mpr (List.nodup_dedup _)),
      List.length_reverse]
  have zero : ordered f.hit (∅ : Finset Profile)=0 := by simp [ordered]
  simp only [List.append_nil,eq,List.toFinset_nil,zero,zero_add] at cmp
  simp only [List.length_nil,zero_add] at h
  omega

#print axioms checked_subset
end Erdos132.QuadraticPalette
