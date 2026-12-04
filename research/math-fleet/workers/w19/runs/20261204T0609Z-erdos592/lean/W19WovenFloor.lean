/- SPDX-License-Identifier: Apache-2.0
Use a tail of the same Builder sequence to raise the starting floor.
-/
import W19FullPhysicalFamily

namespace W19WovenFloor
open W19FullPhysicalFamily W19SparseBuilderLoss W19MarkedCuts

theorem reindex {g h : ℕ → ℕ} (hh : StrictMono h) (s : List Event) (p : List ℕ)
    (sp : Spaced (g∘h) p s) : Spaced g p s := by
  induction s generalizing p with
  | nil => trivial
  | cons e s ih =>
    cases e with
    | cut => exact sp
    | architect n => exact ih _ sp
    | builder n =>
      obtain ⟨⟨k,len,bound,point⟩,rest⟩ := sp
      exact ⟨⟨h k,len.trans (hh.id_le _),fun x hx => (bound x hx).trans (hh.id_le _),point⟩,ih _ rest⟩

theorem numbers_in_range {g : ℕ → ℕ} (s : List Event) (p : List ℕ) (sp : Spaced g p s) :
    ∀ n∈s.filterMap Event.number,n∈Set.range g := by
  induction s generalizing p with
  | nil => simp
  | cons e s ih =>
    cases e with
    | cut => exact sp.elim
    | architect n => exact ih _ sp
    | builder n =>
      obtain ⟨⟨k,_,_,point⟩,rest⟩ := sp
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨k,point⟩
      · exact ih _ rest _ ha

theorem lift {g : ℕ → ℕ} (hg : StrictMono g) (floor : ℕ)
    (w : Woven (fun n => g (n+(floor+1))) 0) : Woven g floor := by
  obtain ⟨S,full,pairs⟩ := w
  refine ⟨S,full,?_⟩
  intro x hx y hy lt
  obtain ⟨l,r,s,b,left,right,shuffle,clock,sp⟩ := pairs x hx y hy lt
  let h (n : ℕ) := n+(floor+1)
  have hh : StrictMono h := fun _ _ hab => Nat.add_lt_add_right hab _
  refine ⟨l,r,s,b,left,right,shuffle,List.pairwise_cons.mpr ⟨?_,(List.pairwise_cons.mp clock).2⟩,
    reindex (g:=g) (h:=h) hh s [] sp⟩
  intro n hn
  obtain ⟨k,rfl⟩ := numbers_in_range s [] sp n hn
  exact (show floor<k+(floor+1) by omega).trans_le (hg.id_le _)

end W19WovenFloor
