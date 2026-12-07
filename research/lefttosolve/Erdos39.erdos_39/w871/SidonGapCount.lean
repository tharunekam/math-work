prelude
import PeakExtension
import Init.Data.List.Erase
import Init.Data.List.Range
import Init.Data.List.Pairwise

namespace Erdos39.SidonGapCount
open PeakExtension

private def gap (x y : Nat) := if x<y then y-x else x-y

private theorem same_pair {A : Nat → Prop} (hr : Ruler A) {x y a b : Nat}
    (hx : A x) (hy : A y) (ha : A a) (hb : A b) (_hne : x≠y) (hne' : a≠b)
    (he : gap x y=gap a b) : (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  by_cases h : x<y <;> by_cases k : a<b <;> simp only [gap,h,k,if_true,if_false] at he
  · exact Or.inl (hr hx hy ha hb h k he)
  · exact Or.inr (hr hx hy hb ha h (by omega) he)
  · obtain ⟨h₁,h₂⟩ := hr hy hx ha hb (by omega) k he
    exact Or.inr ⟨h₂,h₁⟩
  · obtain ⟨h₁,h₂⟩ := hr hy hx hb ha (by omega) (by omega) he
    exact Or.inl ⟨h₂,h₁⟩

private def gaps : List Nat → List Nat
  | [] => []
  | x::xs => xs.map (gap x) ++ gaps xs

private theorem member {xs : List Nat} (nd : xs.Nodup) {g : Nat} (hg : g∈gaps xs) :
    ∃ x∈xs, ∃ y∈xs, x≠y ∧ g=gap x y := by
  induction xs with
  | nil => simp [gaps] at hg
  | cons x xs ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_append.mp hg with h|h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact ⟨x,List.mem_cons_self,y,List.mem_cons_of_mem _ hy,fun e => nx (e ▸ hy),rfl⟩
    · obtain ⟨a,ha,b,hb,ne,e⟩ := ih nd h
      exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,ne,e⟩

private theorem distinct {A : Nat → Prop} (hr : Ruler A) (xs : List Nat)
    (nd : xs.Nodup) (inside : ∀ a∈xs, A a) : (gaps xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    have hx := inside x List.mem_cons_self
    have ht (a : Nat) (ha : a∈xs) := inside a (List.mem_cons_of_mem _ ha)
    have ne (a : Nat) (ha : a∈xs) : x≠a := fun e => nx (e ▸ ha)
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ nd), ih nd ht,?_⟩
    · intro a b ha hb ab he
      rcases same_pair hr hx (ht _ ha) hx (ht _ hb) (ne _ ha) (ne _ hb) he with eq|eq
      · exact ab eq.2
      · exact ne _ hb eq.1
    · intro g hg d hd he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      obtain ⟨b,hb,c,hc,ne',rfl⟩ := member nd hd
      rcases same_pair hr hx (ht _ ha) (ht _ hb) (ht _ hc) (ne _ ha) ne' he with eq|eq
      · exact ne _ hb eq.1
      · exact ne _ hc eq.1

private theorem pairs (xs : List Nat) : 2*(gaps xs).length=xs.length*(xs.length-1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [gaps,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.mul_add,
      Nat.one_mul,Nat.add_sub_cancel] at *
    generalize hs : xs.length=n at ih ⊢
    cases n with
    | zero => simp at *; omega
    | succ n =>
      simp only [Nat.succ_sub_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
      omega

private theorem length_subset (xs ys : List Nat) (hd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    have hy := sub x List.mem_cons_self
    have hl := List.length_erase_of_mem hy
    have hn := ih (ys.erase x) ht (by
      intro a ha
      apply (List.mem_erase_of_ne _).mpr (sub a (List.mem_cons_of_mem _ ha))
      intro he
      exact hx (he ▸ ha))
    have hp : ys.length > 0 := List.length_pos_of_mem hy
    simp only [List.length_cons]
    omega


/-- Every ordered list of distinct members of a Sidon set in [0,p) spends
one of p-1 possible positive gaps for each unordered pair of its members. -/
theorem bound {A : Nat → Prop} (hr : Ruler A) (xs : List Nat) (p : Nat)
    (nd : xs.Nodup) (inside : ∀ x∈xs, A x ∧ x<p) :
    xs.length*(xs.length-1) ≤ 2*(p-1) := by
  have nodup := distinct hr xs nd (fun x hx => (inside x hx).1)
  have sub : gaps xs ⊆ List.range' 1 (p-1) := by
    intro g hg
    obtain ⟨x,hx,y,hy,ne,rfl⟩ := member nd hg
    have h₁ := (inside x hx).2
    have h₂ := (inside y hy).2
    apply List.mem_range'.mpr
    refine ⟨gap x y-1,?_,?_⟩ <;> unfold gap <;> split <;> omega
  have h := length_subset (gaps xs) (List.range' 1 (p-1)) nodup (fun _ h => sub h)
  rw [List.length_range'] at h
  rw [← pairs]
  omega

end Erdos39.SidonGapCount
