/- SPDX-License-Identifier: Apache-2.0
Enumeration of ordered positive data in nonempty consecutive groups.
The group sizes count entries, and the table parameter sums their values.
-/
import Mathlib.Data.List.Basic

namespace W19TableEnumeration

def next : List ℕ → List (List ℕ)
  | [] => [[1]]
  | a::xs => [1::a::xs, (a+1)::xs]

def compositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (compositions n).flatMap next

theorem compositions_sound {n : ℕ} {xs : List ℕ} (h : xs∈compositions n) :
    xs.sum=n ∧ ∀ a∈xs, 0<a := by
  induction n generalizing xs with
  | zero =>
    have eq : xs=[] := List.mem_singleton.mp h
    simp [eq]
  | succ n ih =>
    obtain ⟨ys,hy,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨hs,hp⟩ := ih hy
    cases ys with
    | nil =>
      have eq : xs=[1] := List.mem_singleton.mp hx
      change 0=n at hs
      subst n
      simp [eq]
    | cons a ys =>
      have ha := hp a (by simp)
      have ht (b : ℕ) (hb : b∈ys) := hp b (List.mem_cons_of_mem _ hb)
      change a+ys.sum=n at hs
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨by simp only [List.sum_cons]; omega,by simpa using hp⟩
      · have eq : xs=(a+1)::ys := List.mem_singleton.mp hx
        subst xs
        exact ⟨by simp only [List.sum_cons]; omega,by simpa using ht⟩

theorem compositions_complete {n : ℕ} {xs : List ℕ} (hs : xs.sum=n)
    (hp : ∀ a∈xs, 0<a) : xs∈compositions n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [compositions]
    | cons a xs => have := hp a (by simp); simp only [List.sum_cons] at hs; omega
  | succ n ih =>
    cases xs with
    | nil => simp at hs
    | cons a xs =>
      have ha := hp a (by simp)
      have ht (b : ℕ) (hb : b∈xs) := hp b (List.mem_cons_of_mem _ hb)
      change a+xs.sum=n+1 at hs
      cases a with
      | zero => omega
      | succ a =>
        cases a with
        | zero =>
          refine List.mem_flatMap.mpr ⟨xs,ih (by omega) ht,?_⟩
          cases xs <;> simp [next]
        | succ a =>
          refine List.mem_flatMap.mpr ⟨(a+1)::xs,ih ?_ ?_,?_⟩
          · change a+1+xs.sum=n
            omega
          · simpa using ht
          · simp [next]

def group {α : Type*} : List ℕ → List α → List (List α)
  | [],_ => []
  | k::ks,xs => xs.take k :: group ks (xs.drop k)

theorem group_lengths {α : Type*} (t : List (List α)) :
    group (t.map List.length) t.flatten=t := by
  induction t with
  | nil => rfl
  | cons row t ih =>
    change (row++t.flatten).take row.length :: group (t.map List.length)
      ((row++t.flatten).drop row.length) = row::t
    rw [List.take_append_length,List.drop_left,ih]

def tables (n : ℕ) : List (List (List ℕ)) :=
  (compositions n).flatMap fun xs => (compositions xs.length).map fun ks => group ks xs

theorem complete {t : List (List ℕ)}
    (h : ∀ group∈t, group≠[] ∧ ∀ x∈group, 0<x) :
    t∈tables t.flatten.sum := by
  refine List.mem_flatMap.mpr ⟨t.flatten,compositions_complete rfl ?_,?_⟩
  · intro x hx
    obtain ⟨row,hr,hx⟩ := List.mem_flatten.mp hx
    exact (h row hr).2 x hx
  · refine List.mem_map.mpr ⟨t.map List.length,compositions_complete List.length_flatten.symm ?_,
      group_lengths t⟩
    rintro k hk
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hk
    exact List.length_pos_iff.mpr (h row hr).1

theorem counts_through_four : (List.range 5).map (fun n => (tables n).length)=[1,1,3,9,27] := by
  decide

end W19TableEnumeration
